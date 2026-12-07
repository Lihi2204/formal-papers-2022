module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.ChannelHelpers

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Optimal Transmitter Selection CDF, SOP, and NZSR (`OTS-BKU` and `OTS-BKA`)

This module formalizes Sections III-E and III-F (`\label{sub_sec_ots_bku}` and
`\label{sub_sec_ots_bka}`) of `arXiv:2212.13931v3`: the single-link SNR ratio CDF, the maximum
SNR ratio CDF across $N$ independent transmitters, and the end-to-end SNR ratio CDF, secrecy
outage probability (SOP), and non-zero secrecy rate (NZSR) for `OTS-BKU` and `OTS-BKA`.
All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13931

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

/-! ### Private Product-Measure and Gated-Mixture Helpers -/

private lemma map_prod_pi_eq_pi_prod {ι : Type*} [Fintype ι] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i ↦ (μ i).prod (ν i) := by
  let φ : (ι → α) × (ι → β) → (ι → α × β) := fun p i ↦ (p.1 i, p.2 i)
  have hφ : Measurable φ :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs),
    Measure.prod_apply (hφ (MeasurableSet.univ_pi hs))]
  have hslice : ∀ x : ι → α,
      (Measure.pi ν) (Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s)) =
        ∏ i : ι, ν i (Prod.mk (x i) ⁻¹' s i) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i ↦ Prod.mk (x i) ⁻¹' s i := by
      ext y
      simp [φ]
    rw [hpre, Measure.pi_pi]
  simp_rw [hslice]
  rw [TauCeti.lintegral_fintype_prod_eq_prod μ (f := fun i a ↦ ν i (Prod.mk a ⁻¹' s i))
    (fun i ↦ measurable_measure_prodMk_left (hs i))]
  refine Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (hs i)).symm

private lemma cdf_ite_bool_one_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Bool} {X : Ω → ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hB : HasLaw B (bernoulliBool s) P) (hX_meas : AEMeasurable X P)
    (hBX : IndepFun B X P) {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map fun ω ↦ if B ω then X ω else 1) y = (1 - s) + s * cdf (P.map X) y := by
  let g : Bool × ℝ → ℝ := fun p ↦ if p.1 then p.2 else 1
  have hg : Measurable g :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const
  have hmeas : AEMeasurable (fun ω ↦ if B ω then X ω else 1) P :=
    hg.comp_aemeasurable (hB.aemeasurable.prodMk hX_meas)
  rw [MeasureTheory.Measure.cdf_map P _ hmeas y]
  have hpart : ((fun ω ↦ if B ω then X ω else 1) ⁻¹' Iic y) =
      {ω | B ω = false} ∪ ({ω | B ω = true} ∩ (X ⁻¹' Iic y)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases hBω : B ω <;> simp [hy]
  have hdisj : Disjoint {ω | B ω = false} ({ω | B ω = true} ∩ (X ⁻¹' Iic y)) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have h1' : B ω = false := h1
    have h2' : B ω = true := h2.1
    rw [h1'] at h2'
    exact Bool.false_ne_true h2'
  have hmeas_T : NullMeasurableSet {ω | B ω = true} P :=
    hB.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton true)
  have hmeas_X : NullMeasurableSet (X ⁻¹' Iic y) P :=
    hX_meas.nullMeasurableSet_preimage measurableSet_Iic
  rw [hpart, measureReal_union₀ (hmeas_T.inter hmeas_X) hdisj.aedisjoint]
  have hP_false : P.real {ω | B ω = false} = 1 - s := by
    have hpre : B ⁻¹' {false} = {ω | B ω = false} := rfl
    rw [← hpre, ← map_measureReal_apply_of_aemeasurable hB.aemeasurable
      (measurableSet_singleton false), hB.map_eq, measureReal_def, bernoulliBool_apply_false s,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hs1)]
  have hP_true : P.real {ω | B ω = true} = s := by
    have hpre : B ⁻¹' {true} = {ω | B ω = true} := rfl
    rw [← hpre, ← map_measureReal_apply_of_aemeasurable hB.aemeasurable
      (measurableSet_singleton true), hB.map_eq, measureReal_def, bernoulliBool_apply_true s,
      ENNReal.toReal_ofReal hs0]
  have hindep_sets : P ({ω | B ω = true} ∩ (X ⁻¹' Iic y)) =
      P {ω | B ω = true} * P (X ⁻¹' Iic y) :=
    hBX.measure_inter_preimage_eq_mul {true} (Iic y) (measurableSet_singleton true)
      measurableSet_Iic
  rw [hP_false, measureReal_def, hindep_sets, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, hP_true, MeasureTheory.Measure.cdf_map P X hX_meas y]

private lemma measurable_sup'_fin {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]
    {f : Fin N → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x : α ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ f n x) := by
  have hsel : Measurable (fun x : α ↦ argMaxFin fun n ↦ f n x) := measurable_argMaxFin hf
  have hfun : (fun x : α ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ f n x) =
      fun x ↦ f (argMaxFin fun n ↦ f n x) x := by
    ext x
    exact (apply_argMaxFin_eq_sup' fun n ↦ f n x).symm
  rw [hfun]
  intro u hu
  have hpre : (fun x : α ↦ f (argMaxFin fun n ↦ f n x) x) ⁻¹' u =
      ⋃ n : Fin N, (f n ⁻¹' u) ∩ ((fun x : α ↦ argMaxFin fun m ↦ f m x) ⁻¹' {n}) := by
    ext x
    simp [eq_comm]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hf n hu).inter (hsel (measurableSet_singleton n))

/-! ### Single-Link and Maximum SNR Ratio CDFs -/

/-- Closed-form CDF of a single active transmitter's SNR ratio $\Gamma_{\mathrm{R}} =
\frac{1 + \Gamma_{\mathrm{SD}}}{1 + \Gamma_{\mathrm{SE}}}$ for exponential $\Gamma_{\mathrm{SD}}$
and independent colluding hypoexponential $\Gamma_{\mathrm{SE}}$ with pairwise distinct positive
rates at any $y \ge 1$. -/
theorem cdf_snrRatio_single_eq {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {lamD : ℝ} {lamE : Fin K → ℝ}
    (hlamD : 0 < lamD) (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hSD_law : HasLaw X (expMeasure lamD) P)
    (hSE_law : HasLaw Y (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hXY : IndepFun X Y P) {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (snrRatio X Y)) y =
      1 - ∑ k : Fin K,
        hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (y - 1))) / (lamD * y + lamE k) := by
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  have hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
    have hpos : ∀ᵐ x ∂(P.map Y), 0 < x := by
      rw [hSE_law.map_eq]
      exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
    exact (ae_of_ae_map hSE_law.aemeasurable hpos).mono fun _ h ↦ h.le
  rw [cdf_snrRatio_eq_integral hXY hSD_law hSE_law hY_nonneg y,
    integral_exp_hypo_cdf_comp_mul_add_sub hlamE_pos hlamE_inj hlamD hy]

/-- Closed-form CDF of $\max_{n \in \{1,\dots,N\}} \Gamma_{\mathrm{R}}^{(n)}$ across $N$
independent identically distributed transmitters at any $y \ge 1$. -/
theorem cdf_maxSnrRatio_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {SD SE : Fin N → Ω → ℝ}
    {lamD : ℝ} {lamE : Fin K → ℝ}
    (hlamD : 0 < lamD) (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hSD_SE : IndepFun (fun ω n ↦ SD n ω) (fun ω n ↦ SE n ω) P)
    {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ snrRatio (SD n) (SE n) ω))
        y =
      1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (y - 1))) /
          (lamD * y + lamE k)) ^ n := by
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let μD := expMeasure lamD
  let μE := TauCeti.Probability.hypoexponentialMeasure lamE
  have hmD : AEMeasurable (fun ω n ↦ SD n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable
  have hmE : AEMeasurable (fun ω n ↦ SE n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable
  have hmapD : P.map (fun ω n ↦ SD n ω) = Measure.pi fun _ : Fin N ↦ μD := by
    rw [hSD_indep.map_fun_eq_pi_map fun n ↦ (hSD_law n).aemeasurable]
    congr 1; funext n; exact (hSD_law n).map_eq
  have hmapE : P.map (fun ω n ↦ SE n ω) = Measure.pi fun _ : Fin N ↦ μE := by
    rw [hSE_indep.map_fun_eq_pi_map fun n ↦ (hSE_law n).aemeasurable]
    congr 1; funext n; exact (hSE_law n).map_eq
  have hmapDE : P.map (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) =
      (Measure.pi fun _ : Fin N ↦ μD).prod (Measure.pi fun _ : Fin N ↦ μE) := by
    rw [hSD_SE.map_prod_eq_prod_map_map hmD hmE, hmapD, hmapE]
  let φ : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ × ℝ) := fun p n ↦ (p.1 n, p.2 n)
  have hφ : Measurable φ :=
    Measurable.of_eval fun n ↦
      ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
  have hmap_pairs : P.map (fun ω n ↦ (SD n ω, SE n ω)) =
      Measure.pi fun _ : Fin N ↦ μD.prod μE := by
    have hcomp : (fun ω n ↦ (SD n ω, SE n ω)) =
        φ ∘ fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hmD.prodMk hmE),
      hmapDE, map_prod_pi_eq_pi_prod]
  have hpair_law : ∀ n : Fin N, HasLaw (fun ω ↦ (SD n ω, SE n ω)) (μD.prod μE) P := fun n ↦ by
    refine ⟨(hSD_law n).aemeasurable.prodMk (hSE_law n).aemeasurable, ?_⟩
    have hcomp : (fun ω ↦ (SD n ω, SE n ω)) =
        (fun f : Fin N → ℝ × ℝ ↦ f n) ∘ fun ω m ↦ (SD m ω, SE m ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable
      (aemeasurable_pi_iff.mpr fun m ↦ (hSD_law m).aemeasurable.prodMk (hSE_law m).aemeasurable),
      hmap_pairs, (measurePreserving_eval (fun _ : Fin N ↦ μD.prod μE) n).map_eq]
  have hpair_indep : iIndepFun (fun n ω ↦ (SD n ω, SE n ω)) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun n ↦ (hpair_law n).aemeasurable, hmap_pairs]
    congr 1; funext n; exact (hpair_law n).map_eq.symm
  let r : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1) / (1 + p.2)
  have hr : Measurable r :=
    (measurable_const.add measurable_fst).div (measurable_const.add measurable_snd)
  let μR : Measure ℝ := (μD.prod μE).map r
  let _ : IsProbabilityMeasure μR := ⟨by
    rw [Measure.map_apply hr MeasurableSet.univ]
    exact measure_univ⟩
  have hR_indep : iIndepFun (fun n ↦ snrRatio (SD n) (SE n)) P :=
    hpair_indep.comp (fun _ ↦ r) (fun _ ↦ hr)
  have hR_law : ∀ n : Fin N, HasLaw (snrRatio (SD n) (SE n)) μR P := fun n ↦ by
    refine ⟨hr.comp_aemeasurable (hpair_law n).aemeasurable, ?_⟩
    have hcomp : snrRatio (SD n) (SE n) = r ∘ fun ω ↦ (SD n ω, SE n ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (hpair_law n).aemeasurable,
      (hpair_law n).map_eq]
  let n0 : Fin N := ⟨0, NeZero.pos N⟩
  have hXY0 : IndepFun (SD n0) (SE n0) P :=
    hSD_SE.comp (measurable_pi_apply n0) (measurable_pi_apply n0)
  have hcdf_single : cdf μR y =
      1 - ∑ k : Fin K,
        hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (y - 1))) / (lamD * y + lamE k) := by
    rw [← (hR_law n0).map_eq]
    exact cdf_snrRatio_single_eq hlamD hlamE_pos hlamE_inj (hSD_law n0) (hSE_law n0) hXY0 hy
  rw [TauCeti.Probability.cdf_max_iid hR_indep hR_law y, Fintype.card_fin, hcdf_single,
    one_sub_pow_eq_sum_Icc]

/-! ### `OTS-BKU` End-to-End CDF, SOP, and NZSR -/

/-- Closed-form CDF of the end-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for `OTS-BKU` at
any $y \ge 1$. -/
theorem cdf_snrRatioOtsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (snrRatioOtsBku B SD SE)) y =
      1 - s * ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (y - 1))) /
          (lamD * y + lamE k)) ^ n := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let Q := canonicalChannelMeasure N s lamD lamE
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_canonicalChannelMeasure N K hs0 hs1 hlamD hlamE_pos
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  let ratio0 : Fin N → (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    fun n de ↦ (1 + de.1 n) / (1 + de.2 n)
  have hratio0_meas : ∀ n : Fin N, Measurable (ratio0 n) := fun n ↦
    (measurable_const.add ((measurable_pi_apply n).comp measurable_fst)).div
      (measurable_const.add ((measurable_pi_apply n).comp measurable_snd))
  let σ : (Fin N → ℝ) × (Fin N → ℝ) → Fin N := fun de ↦ argMaxFin fun n ↦ ratio0 n de
  have hσ_meas : Measurable σ := measurable_argMaxFin hratio0_meas
  let rMax : (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    fun de ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ ratio0 n de
  have hrMax_meas : Measurable rMax := measurable_sup'_fin hratio0_meas
  have hbStar_meas : Measurable (fun p : CanonicalChannelTuple N ↦ b0 (σ p.2) p) := by
    intro u hu
    have hpre : (fun p : CanonicalChannelTuple N ↦ b0 (σ p.2) p) ⁻¹' u =
        ⋃ n : Fin N, (b0 n ⁻¹' u) ∩ ((fun p : CanonicalChannelTuple N ↦ σ p.2) ⁻¹' {n}) := by
      ext p; simp [eq_comm]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (((measurable_pi_apply n).comp measurable_fst) hu).inter
        ((hσ_meas.comp measurable_snd) (measurableSet_singleton n))
  have hR_eq : snrRatioOtsBku b0 d0 e0 =
      fun p ↦ if b0 (σ p.2) p then rMax p.2 else 1 := by
    ext p
    simp only [snrRatioOtsBku_apply, gatedSnrRatio_apply, b0, d0, e0, σ, rMax, ratio0]
    have hsup := apply_argMaxFin_eq_sup' (fun n ↦ (1 + p.2.1 n) / (1 + p.2.2 n))
    simp only [snrRatio_apply]
    rw [hsup]
    rfl
  have hrm : Measurable (fun p : CanonicalChannelTuple N ↦ rMax p.2) :=
    hrMax_meas.comp measurable_snd
  have hR_meas : Measurable (snrRatioOtsBku b0 d0 e0) := by
    rw [hR_eq]
    exact Measurable.ite (hbStar_meas (measurableSet_singleton true)) hrm measurable_const
  let Φ : Ω → CanonicalChannelTuple N :=
    fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)
  have hΦ_aemeas : AEMeasurable Φ P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable))
  have hmap_Φ : P.map Φ = Q :=
    map_triples_eq_canonicalChannelMeasure hs0 hs1 hlamD hlamE_pos
      hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
  have hmap_eq : P.map (snrRatioOtsBku B SD SE) = Q.map (snrRatioOtsBku b0 d0 e0) := by
    have hcomp : snrRatioOtsBku B SD SE = snrRatioOtsBku b0 d0 e0 ∘ Φ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hR_meas.aemeasurable hΦ_aemeas, hmap_Φ]
  have hb0_meas : ∀ n : Fin N, Measurable (b0 n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hb0_law : ∀ n : Fin N, HasLaw (b0 n) (bernoulliBool s) Q := fun n ↦ by
    refine ⟨(hb0_meas n).aemeasurable, ?_⟩
    have hcomp : b0 n = (fun f : Fin N → Bool ↦ f n) ∘ Prod.fst := rfl
    dsimp only [Q]
    rw [hcomp, canonicalChannelMeasure_def,
      ← Measure.map_map (measurable_pi_apply n) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin N ↦ bernoulliBool s) n).map_eq]
  have hb0_indep : IndepFun (fun (p : CanonicalChannelTuple N) n ↦ b0 n p)
      (fun p : CanonicalChannelTuple N ↦ p.2) Q := by
    dsimp only [Q]
    rw [canonicalChannelMeasure_def]
    exact indepFun_prod measurable_id measurable_id
  obtain ⟨hbStar_law, hbStar_indep⟩ := hasLaw_and_indepFun_eval_of_indepFun
    hb0_meas hb0_law measurable_snd hb0_indep hσ_meas
  have hbStar_rMax : IndepFun (fun p : CanonicalChannelTuple N ↦ b0 (σ p.2) p)
      (fun p : CanonicalChannelTuple N ↦ rMax p.2) Q :=
    hbStar_indep.comp measurable_id hrMax_meas
  have hmap_rMax : Q.map (fun p : CanonicalChannelTuple N ↦ rMax p.2) =
      P.map (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ snrRatio (SD n) (SE n) ω) := by
    have hcomp : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ snrRatio (SD n) (SE n) ω) =
        (fun p : CanonicalChannelTuple N ↦ rMax p.2) ∘ Φ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hrm.aemeasurable hΦ_aemeas, hmap_Φ]
  have hSD_SE : IndepFun (fun ω n ↦ SD n ω) (fun ω n ↦ SE n ω) P :=
    hSD_BSE.comp measurable_id measurable_snd
  rw [hmap_eq, hR_eq, cdf_ite_bool_one_eq hs0 hs1 hbStar_law hrm.aemeasurable hbStar_rMax hy,
    hmap_rMax,
    cdf_maxSnrRatio_eq hlamD hlamE_pos hlamE_inj hSD_indep hSD_law hSE_indep hSE_law hSD_SE hy]
  ring

/-- Mixture-distribution form of the `OTS-BKU` SNR ratio CDF at any $y \ge 1$. -/
theorem cdf_snrRatioOtsBku_eq_mixture {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (snrRatioOtsBku B SD SE)) y =
      (1 - s) + s * (1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (y - 1))) /
          (lamD * y + lamE k)) ^ n) := by
  rw [cdf_snrRatioOtsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
    hSE_indep hSE_law hB_SDSE hSD_BSE hy]
  ring

/-- Almost-sure positivity of `snrRatioOtsBku B SD SE`. -/
lemma ae_pos_snrRatioOtsBku {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {lamD : ℝ} {lamE : Fin K → ℝ}
    (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, 0 < snrRatioOtsBku B SD SE ω := by
  have hD_pos : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SD n ω :=
    ae_all_iff.mpr fun n ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hSD_law n)
  have hE_pos : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SE n ω :=
    ae_all_iff.mpr fun n ↦ by
      have hpos : ∀ᵐ x ∂(P.map (SE n)), 0 < x := by
        rw [(hSE_law n).map_eq]
        exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
      exact ae_of_ae_map (hSE_law n).aemeasurable hpos
  filter_upwards [hD_pos, hE_pos] with ω hD hE
  simp only [snrRatioOtsBku_apply, gatedSnrRatio_apply]
  split_ifs
  · exact div_pos (by linarith [hD (argMaxFin fun n ↦ snrRatio (SD n) (SE n) ω)])
      (by linarith [hE (argMaxFin fun n ↦ snrRatio (SD n) (SE n) ω)])
  · exact zero_lt_one

/-- AEMeasurability of `snrRatioOtsBku B SD SE`. -/
lemma aemeasurable_snrRatioOtsBku {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSD : ∀ n, AEMeasurable (SD n) P)
    (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (snrRatioOtsBku B SD SE) P := by
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  let ratio0 : Fin N → (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    fun n de ↦ (1 + de.1 n) / (1 + de.2 n)
  have hratio0_meas : ∀ n : Fin N, Measurable (ratio0 n) := fun n ↦
    (measurable_const.add ((measurable_pi_apply n).comp measurable_fst)).div
      (measurable_const.add ((measurable_pi_apply n).comp measurable_snd))
  let sel : CanonicalChannelTuple N → Fin N := fun p ↦ argMaxFin fun n ↦ ratio0 n p.2
  have hsel_meas : Measurable sel := (measurable_argMaxFin hratio0_meas).comp measurable_snd
  have hb_meas : Measurable (fun p : CanonicalChannelTuple N ↦ b0 (sel p) p) := by
    intro u hu
    have hpre : (fun p : CanonicalChannelTuple N ↦ b0 (sel p) p) ⁻¹' u =
        ⋃ n : Fin N, (b0 n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (((measurable_pi_apply n).comp measurable_fst) hu).inter
        (hsel_meas (measurableSet_singleton n))
  have hrMax_meas : Measurable (fun p : CanonicalChannelTuple N ↦
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ ratio0 n p.2) :=
    (measurable_sup'_fin hratio0_meas).comp measurable_snd
  have hR_eq : snrRatioOtsBku b0 d0 e0 = fun p ↦
      if b0 (sel p) p then Finset.univ.sup' Finset.univ_nonempty fun n ↦ ratio0 n p.2 else 1 := by
    ext p
    simp only [snrRatioOtsBku_apply, gatedSnrRatio_apply, snrRatio_apply, b0, d0, e0, sel, ratio0]
    have hsup := apply_argMaxFin_eq_sup' (fun n ↦ (1 + p.2.1 n) / (1 + p.2.2 n))
    rw [hsup]
  have hR_meas : Measurable (snrRatioOtsBku b0 d0 e0) := by
    rw [hR_eq]
    exact Measurable.ite (hb_meas (measurableSet_singleton true)) hrMax_meas measurable_const
  exact hR_meas.comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk
      ((aemeasurable_pi_iff.mpr hSD).prodMk (aemeasurable_pi_iff.mpr hSE)))

/-- Secrecy outage probability $\mathcal{P}_{\mathrm{out}}(R_{th})$ for `OTS-BKU` at any
threshold rate $R_{th} \ge 0$. -/
theorem sop_otsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop P (snrRatioOtsBku B SD SE) Rth =
      1 - s * ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k *
          Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) / (lamD * (2 : ℝ) ^ Rth + lamE k)) ^ n := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  rw [sop_eq_cdf_exp2 (aemeasurable_snrRatioOtsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioOtsBku hSD_law hSE_law) hRth]
  exact cdf_snrRatioOtsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
    hSE_indep hSE_law hB_SDSE hSD_BSE h1

/-- Non-zero secrecy rate $\mathcal{P}_{\mathrm{NZ}}$ for `OTS-BKU`. -/
theorem nzsr_otsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    nzsr P (snrRatioOtsBku B SD SE) =
      s * ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD + lamE k)) ^ n := by
  rw [nzsr_eq_one_sub_sop_zero (aemeasurable_snrRatioOtsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioOtsBku hSD_law hSE_law),
    sop_otsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE le_rfl]
  simp

/-! ### `OTS-BKA` End-to-End CDF, SOP, and NZSR -/

/-- Almost-sure positivity of `snrRatioOtsBka B SD SE`. -/
lemma ae_pos_snrRatioOtsBka {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {lamD : ℝ} {lamE : Fin K → ℝ}
    (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, 0 < snrRatioOtsBka B SD SE ω := by
  have hD_pos : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SD n ω :=
    ae_all_iff.mpr fun n ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hSD_law n)
  have hE_pos : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SE n ω :=
    ae_all_iff.mpr fun n ↦ by
      have hpos : ∀ᵐ x ∂(P.map (SE n)), 0 < x := by
        rw [(hSE_law n).map_eq]
        exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
      exact ae_of_ae_map (hSE_law n).aemeasurable hpos
  filter_upwards [hD_pos, hE_pos] with ω hD hE
  simp only [snrRatioOtsBka_apply, snrRatio_apply]
  split_ifs with hS
  · exact div_pos
      (by linarith [hD (argMaxFinset (activeTransmitters B ω) hS
        fun n ↦ (1 + SD n ω) / (1 + SE n ω))])
      (by linarith [hE (argMaxFinset (activeTransmitters B ω) hS
        fun n ↦ (1 + SD n ω) / (1 + SE n ω))])
  · exact zero_lt_one

/-- AEMeasurability of `snrRatioOtsBka B SD SE`. -/
lemma aemeasurable_snrRatioOtsBka {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSD : ∀ n, AEMeasurable (SD n) P)
    (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (snrRatioOtsBka B SD SE) P := by
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  have hg_sum : snrRatioOtsBka b0 d0 e0 = fun p ↦
      ∑ A : Finset (Fin N),
        if p.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then
            let nStar := argMaxFinset A hA fun n ↦ snrRatio (d0 n) (e0 n) p
            snrRatio (d0 nStar) (e0 nStar) p
          else 1)
        else 0 := by
    ext p
    have huniq := (activeTransmitters_eq_iff p.1 (activeTransmitters b0 p)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 p)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd huniq h]; rfl
    · intro A _ hne
      refine ite_eq_right_iff.mpr fun heq ↦ ?_
      exact absurd ((activeTransmitters_eq_iff p.1 A).mpr heq).symm hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hg_meas : Measurable (snrRatioOtsBka b0 d0 e0) := by
    rw [hg_sum]
    refine Finset.measurable_sum Finset.univ fun A _ ↦
      Measurable.ite (measurable_fst (measurableSet_singleton _)) ?_ measurable_const
    by_cases hA : A.Nonempty
    · simp only [hA, ↓reduceDIte]
      let ratio0 : Fin N → CanonicalChannelTuple N → ℝ :=
        fun n p ↦ (1 + d0 n p) / (1 + e0 n p)
      have hratio0_meas : ∀ n : Fin N, Measurable (ratio0 n) := fun n ↦
        (measurable_const.add ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))
          |>.div
          (measurable_const.add
            ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)))
      let sel : CanonicalChannelTuple N → Fin N := fun p ↦ argMaxFinset A hA fun n ↦ ratio0 n p
      have hsel_meas : Measurable sel := measurable_argMaxFinset A hA hratio0_meas
      have hd_meas : Measurable (fun p : CanonicalChannelTuple N ↦ d0 (sel p) p) := by
        intro u hu
        have hpre : (fun p : CanonicalChannelTuple N ↦ d0 (sel p) p) ⁻¹' u =
            ⋃ n : Fin N, (d0 n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
        rw [hpre]
        exact MeasurableSet.iUnion fun n ↦
          (((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)) hu).inter
            (hsel_meas (measurableSet_singleton n))
      have he_meas : Measurable (fun p : CanonicalChannelTuple N ↦ e0 (sel p) p) := by
        intro u hu
        have hpre : (fun p : CanonicalChannelTuple N ↦ e0 (sel p) p) ⁻¹' u =
            ⋃ n : Fin N, (e0 n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
        rw [hpre]
        exact MeasurableSet.iUnion fun n ↦
          (((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)) hu).inter
            (hsel_meas (measurableSet_singleton n))
      exact (measurable_const.add hd_meas).div (measurable_const.add he_meas)
    · simp only [hA, ↓reduceDIte]
      exact measurable_const
  exact hg_meas.comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk
      ((aemeasurable_pi_iff.mpr hSD).prodMk (aemeasurable_pi_iff.mpr hSE)))

/-- Closed-form CDF of the end-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for `OTS-BKA` at
any $y \ge 1$. -/
theorem cdf_snrRatioOtsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (snrRatioOtsBka B SD SE)) y =
      1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (y - 1))) /
          (lamD * y + lamE k)) ^ n := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let μB := bernoulliBool s
  let μD := expMeasure lamD
  let μE := TauCeti.Probability.hypoexponentialMeasure lamE
  let μT : Measure (Bool × ℝ × ℝ) := μB.prod (μD.prod μE)
  let g : Bool × ℝ × ℝ → ℝ := fun t ↦ if t.1 then (1 + t.2.1) / (1 + t.2.2) else 1
  have hg_meas : Measurable g :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      ((measurable_const.add (measurable_fst.comp measurable_snd)).div
        (measurable_const.add (measurable_snd.comp measurable_snd)))
      measurable_const
  let μG : Measure ℝ := μT.map g
  let _ : IsProbabilityMeasure μG := ⟨by
    rw [Measure.map_apply hg_meas MeasurableSet.univ]
    exact measure_univ⟩
  let G : Fin N → Ω → ℝ := fun n ↦ gatedSnrRatio (B n) (SD n) (SE n)
  have hle_iff : ∀ ω : Ω, snrRatioOtsBka B SD SE ω ≤ y ↔ ∀ n : Fin N, G n ω ≤ y := fun ω ↦ by
    simp only [snrRatioOtsBka_apply, G, gatedSnrRatio_apply]
    by_cases hS : (activeTransmitters B ω).Nonempty
    · simp only [hS, ↓reduceDIte]
      have hsup := apply_argMaxFinset_eq_sup' (activeTransmitters B ω) hS
        (fun n ↦ snrRatio (SD n) (SE n) ω)
      rw [hsup, Finset.sup'_le_iff]
      constructor
      · intro h n
        cases hBn : B n ω
        · simpa using hy
        · have hmem : n ∈ activeTransmitters B ω := by
            simp [activeTransmitters_apply, hBn]
          simpa [snrRatio_apply] using h n hmem
      · intro h n hn
        have hBn : B n ω = true := (Finset.mem_filter.mp hn).2
        simpa [hBn, snrRatio_apply] using h n
    · simp only [hS, ↓reduceDIte, hy, true_iff]
      intro n
      cases hBn : B n ω
      · simpa using hy
      · exfalso
        exact hS ⟨n, by simp [activeTransmitters_apply, hBn]⟩
  have hG_aemeas : AEMeasurable (fun ω n ↦ G n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦
      hg_meas.comp_aemeasurable
        ((hB_law n).aemeasurable.prodMk ((hSD_law n).aemeasurable.prodMk (hSE_law n).aemeasurable))
  have hmap_G : P.map (fun ω n ↦ G n ω) = Measure.pi fun _ : Fin N ↦ μG := by
    let Φ : Ω → CanonicalChannelTuple N :=
      fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)
    have hΦ_aemeas : AEMeasurable Φ P :=
      (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
        ((aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable).prodMk
          (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable))
    have hmap_Φ : P.map Φ = canonicalChannelMeasure N s lamD lamE :=
      map_triples_eq_canonicalChannelMeasure hs0 hs1 hlamD hlamE_pos
        hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
    let ψ1 : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ × ℝ) := fun de n ↦ (de.1 n, de.2 n)
    have hψ1 : Measurable ψ1 :=
      Measurable.of_eval fun n ↦
        ((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)
    let ψ2 : (Fin N → Bool) × (Fin N → ℝ × ℝ) → (Fin N → Bool × ℝ × ℝ) :=
      fun p n ↦ (p.1 n, p.2 n)
    have hψ2 : Measurable ψ2 :=
      Measurable.of_eval fun n ↦
        ((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)
    let ψG : (Fin N → Bool × ℝ × ℝ) → (Fin N → ℝ) := fun f n ↦ g (f n)
    have hψG : Measurable ψG := Measurable.of_eval fun n ↦ hg_meas.comp (measurable_pi_apply n)
    have hcomp : (fun ω n ↦ G n ω) = (ψG ∘ ψ2 ∘ Prod.map id ψ1) ∘ Φ := rfl
    rw [hcomp,
      ← AEMeasurable.map_map_of_aemeasurable
        (hψG.comp (hψ2.comp (measurable_id.prodMap hψ1))).aemeasurable hΦ_aemeas,
      hmap_Φ, canonicalChannelMeasure_def,
      ← Measure.map_map hψG (hψ2.comp (measurable_id.prodMap hψ1)),
      ← Measure.map_map hψ2 (measurable_id.prodMap hψ1),
      ← Measure.map_prod_map _ _ measurable_id hψ1, Measure.map_id,
      map_prod_pi_eq_pi_prod, map_prod_pi_eq_pi_prod]
    refine (Measure.pi_eq fun s' hs' ↦ ?_).symm
    rw [Measure.map_apply hψG (MeasurableSet.univ_pi hs')]
    have hpre : ψG ⁻¹' Set.univ.pi s' = Set.univ.pi fun n ↦ g ⁻¹' s' n := by
      ext f; simp [ψG]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun n _ ↦ (Measure.map_apply hg_meas (hs' n)).symm
  have hcdf_G : cdf μG y =
      1 - s * ∑ k : Fin K,
        hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (y - 1))) / (lamD * y + lamE k) := by
    have hB_T : HasLaw (fun t : Bool × ℝ × ℝ ↦ t.1) μB μT := by
      refine ⟨measurable_fst.aemeasurable, ?_⟩
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hD_T : HasLaw (fun t : Bool × ℝ × ℝ ↦ t.2.1) μD μT := by
      refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
      have hcomp : (fun t : Bool × ℝ × ℝ ↦ t.2.1) = Prod.fst ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    have hE_T : HasLaw (fun t : Bool × ℝ × ℝ ↦ t.2.2) μE μT := by
      refine ⟨(measurable_snd.comp measurable_snd).aemeasurable, ?_⟩
      have hcomp : (fun t : Bool × ℝ × ℝ ↦ t.2.2) = Prod.snd ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
    have hB_DE_T : IndepFun (fun t : Bool × ℝ × ℝ ↦ t.1) (fun t ↦ (t.2.1, t.2.2)) μT :=
      indepFun_prod measurable_id measurable_id
    have hD_E_T : IndepFun (fun t : Bool × ℝ × ℝ ↦ t.2.1) (fun t ↦ t.2.2) μT :=
      (indepFun_prod_mid μB μD μE).comp measurable_id measurable_snd
    have hE_nonneg : ∀ᵐ t ∂μT, 0 ≤ t.2.2 := by
      have hpos : ∀ᵐ x ∂(μT.map fun t : Bool × ℝ × ℝ ↦ t.2.2), 0 < x := by
        rw [hE_T.map_eq]
        exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
      exact (ae_of_ae_map hE_T.aemeasurable hpos).mono fun _ h ↦ h.le
    have hcdf_g := cdf_gatedSnrRatio_eq hs0 hs1 hB_T hB_DE_T hD_E_T hD_T hE_T hE_nonneg hy
    have hμG_eq : μG = μT.map (gatedSnrRatio (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2)) := rfl
    rw [hμG_eq, hcdf_g, integral_exp_hypo_cdf_comp_mul_add_sub hlamE_pos hlamE_inj hlamD hy]
    ring
  have hmeas_bka := aemeasurable_snrRatioOtsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  rw [MeasureTheory.Measure.cdf_map P (snrRatioOtsBka B SD SE) hmeas_bka y]
  have hpre_eq : snrRatioOtsBka B SD SE ⁻¹' Iic y =
      (fun ω n ↦ G n ω) ⁻¹' Set.univ.pi (fun _ : Fin N ↦ Iic y) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ_pi]
    exact hle_iff ω
  rw [hpre_eq, ← map_measureReal_apply_of_aemeasurable hG_aemeas
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic),
    hmap_G, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, ← cdf_eq_real, hcdf_G, one_sub_pow_eq_sum_Icc]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_pow]
  ring

/-- Secrecy outage probability $\mathcal{P}_{\mathrm{out}}(R_{th})$ for `OTS-BKA` at any
threshold rate $R_{th} \ge 0$. -/
theorem sop_otsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop P (snrRatioOtsBka B SD SE) Rth =
      1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k *
          Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) / (lamD * (2 : ℝ) ^ Rth + lamE k)) ^ n := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  rw [sop_eq_cdf_exp2 (aemeasurable_snrRatioOtsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioOtsBka hSD_law hSE_law) hRth]
  exact cdf_snrRatioOtsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
    hSE_indep hSE_law hB_SDSE hSD_BSE h1

/-- Non-zero secrecy rate $\mathcal{P}_{\mathrm{NZ}}$ for `OTS-BKA`. -/
theorem nzsr_otsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    nzsr P (snrRatioOtsBka B SD SE) =
      ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD + lamE k)) ^ n := by
  rw [nzsr_eq_one_sub_sop_zero (aemeasurable_snrRatioOtsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioOtsBka hSD_law hSE_law),
    sop_otsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE le_rfl]
  simp

end Papers.arxiv_2212_13931

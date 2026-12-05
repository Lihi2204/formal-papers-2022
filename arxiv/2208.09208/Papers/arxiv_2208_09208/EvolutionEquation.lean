/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208,
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BoxFourier
public import Papers.arxiv_2208_09208.KineticConjugation

import PaperLib.Analysis.Fourier.BoxMomentLimits
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gauge-Invariant Semi-Discrete Wigner Evolution Equation and Properties

Formalizes the derivation and properties of the gauge-invariant semi-discrete Wigner evolution
equation `\eqref{IWE}` (Sections II.B–II.C of *Gauge-Invariant Semi-Discrete Wigner Theory*,
`arXiv:2208.09208v1`, Phys. Rev. A 106, 052213 (2022)) on `Mathlib`,
`PaperLib.Analysis.Fourier.BoxFourier`, and `Papers.arxiv_2208_09208.KineticConjugation`
under standard Lean axioms.

## Main declarations and source correspondence (`main.tex` lines 393–616)

All declarations below are in `Papers.arxiv_2208_09208`
(`main.tex`, `arXiv:2208.09208v1`):
* `\eqref{IF}` (lines 393–413): `kernelIF_eq_discreteConvolution`,
  `kernelIF_eq_sum_discreteConvolution`.
* `\eqref{De}`, `\eqref{Ddetailed}` (lines 420–455): `partialCoord_discreteWigner_eq`,
  `kineticDriftRHS`, `kineticDriftIntegralDe_eq_discreteSum`.
* `\eqref{calP}`, `\eqref{rhs}`, `\eqref{phiV}`, `\eqref{tau}` (lines 458–541): `calPIntegral`,
  `calPIntegral_eq_tsum_discreteWignerPotential`, `rhsTimeDerivIntegral_eq_sub`,
  `wilsonLine_scalarPotential_eq_sub`, `mathcalTIntegral`, `mathcalT_eq_dt_sub_electricSum`.
* `\eqref{IWE}` (`\eqref{main}`), `\eqref{harmonic}`, witness (lines 542–616):
  `wignerEvolutionEqIWE`, `wignerEvolutionEqIWE_of_vonNeumannComEq`,
  `wignerEvolutionEqIWE_gauge_invariant`, `wignerEvolutionEqIWE_electrostatic`,
  `kernelDF_const_electric`, `not_summable_norm_harmonic_axis`,
  `tendsto_norm_kernelDF_const_electric_atTop`, `integral_tau_kernelHF_const_magnetic_eq_zero`,
  `integral_tau_eta_kernelIF_const_magnetic_eq_zero`,
  `wignerEvolutionEqIWE_homogeneous_magnetic_iff`, `exists_nontrivial_wignerEvolutionEqIWE_witness`.
See `README.md#formalization-notes` for errata in later sections (none in this module).
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2208_09208

section BoxAnalysisHelpers

private lemma centeredBox_subset_Icc (L : Vec3) :
    Fourier.centeredBox L ⊆ Set.Icc (fun i ↦ -(L i / 2)) (fun i ↦ L i / 2) := fun _ hs ↦
  ⟨fun i ↦ (Fourier.mem_centeredBox.1 hs i).1.le, fun i ↦ (Fourier.mem_centeredBox.1 hs i).2.le⟩

private lemma integrableOn_centeredBox_of_continuous {L : Vec3} {E : Type*}
    [NormedAddCommGroup E] {f : Vec3 → E} (hf : Continuous f) :
    IntegrableOn f (Fourier.centeredBox L) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (centeredBox_subset_Icc L)

private lemma volume_centeredBox_ne_top (L : Vec3) : volume (Fourier.centeredBox L) ≠ ⊤ := by
  by_cases h : ∀ i, 0 ≤ L i
  · rw [Fourier.volume_centeredBox h]; exact ENNReal.ofReal_ne_top
  · push Not at h; obtain ⟨i, _⟩ := h
    rw [show Fourier.centeredBox L = ∅ from Set.eq_empty_iff_forall_notMem.2 fun s hs ↦ by
      linarith [(Fourier.mem_centeredBox.1 hs i).1, (Fourier.mem_centeredBox.1 hs i).2],
      measure_empty]; exact ENNReal.zero_ne_top

private lemma memLp_two_centeredBox_of_continuous {L : Vec3} {f : Vec3 → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Fourier.centeredBox L)) := by
  have _ : IsFiniteMeasure (volume.restrict (Fourier.centeredBox L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_centeredBox_ne_top L).lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable C ((ae_restrict_mem
    (Fourier.measurableSet_centeredBox L)).mono fun s hs ↦
      hC s (centeredBox_subset_Icc L hs))).mono_exponent le_top

private lemma continuous_midpoint (x : Vec3) :
    Continuous fun p : Vec3 × ℝ ↦ (fun i : Fin 3 ↦ x i + p.1 i * p.2 / 2) :=
  continuous_pi fun i ↦ continuous_const.add
    ((((continuous_apply i).comp continuous_fst).mul continuous_snd).div_const 2)

private lemma continuous_intervalIntegral_of_continuous {a b : ℝ} {α E : Type*}
    [TopologicalSpace α] [LocallyCompactSpace α] [FirstCountableTopology α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → ℝ → E}
    (hf : Continuous (Function.uncurry f)) : Continuous fun x ↦ ∫ τ in a..b, f x τ := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨K, hK, hKm⟩ := exists_compact_mem_nhds x₀
  obtain ⟨C, hC⟩ := (hK.prod isCompact_uIcc).exists_bound_of_continuousOn hf.continuousOn
  exact intervalIntegral.continuousAt_of_dominated_interval
    (Eventually.of_forall fun _ ↦
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (eventually_of_mem hKm fun x hx ↦ Eventually.of_forall fun τ hτ ↦
      hC (x, τ) ⟨hx, Set.uIoc_subset_uIcc hτ⟩) intervalIntegrable_const
    (Eventually.of_forall fun _ _ ↦ (hf.comp (continuous_id.prodMk continuous_const)).continuousAt)

private lemma continuous_fin3_sum {α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {f : Fin 3 → α → E} (hf : ∀ l, Continuous (f l)) :
    Continuous fun s ↦ ∑ l : Fin 3, f l s := by
  simp only [Fin.sum_univ_three]; exact ((hf 0).fun_add (hf 1)).fun_add (hf 2)

private lemma intervalIntegral_fin3_sum {a b : ℝ} {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    (∫ τ in a..b, ∑ i : Fin 3, f i τ) = ∑ i : Fin 3, ∫ τ in a..b, f i τ := by
  simp only [Fin.sum_univ_three, intervalIntegral.integral_add ((hf 0).add (hf 1)) (hf 2),
    intervalIntegral.integral_add (hf 0) (hf 1)]

private lemma setIntegral_sum_three {S : Set Vec3} (f : Fin 3 → Vec3 → ℂ)
    (hf : ∀ l, IntegrableOn (f l) S) :
    (∫ s in S, ∑ l : Fin 3, f l s) = ∑ l : Fin 3, ∫ s in S, f l s := by
  simp only [Fin.sum_univ_three]
  rw [integral_add ((hf 0).fun_add (hf 1)) (hf 2), integral_add (hf 0) (hf 1)]

private lemma boxFourierCoeff_fin3_sum (L : Vec3) (f : Fin 3 → Vec3 → ℂ)
    (hf : ∀ j, IntegrableOn (f j) (Fourier.centeredBox L)) (m : Mode3) :
    Fourier.boxFourierCoeff L (fun s ↦ ∑ j : Fin 3, f j s) m =
      ∑ j : Fin 3, Fourier.boxFourierCoeff L (f j) m := by
  simp only [Fin.sum_univ_three]
  rw [Fourier.boxFourierCoeff_add ((hf 0).fun_add (hf 1)) (hf 2) m,
    Fourier.boxFourierCoeff_add (hf 0) (hf 1) m]

private lemma boxAvg_congr {L : Vec3} {f g : Vec3 → ℂ} (h : ∀ s, f s = g s) :
    (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, f s =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, g s :=
  congrArg _ (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ h s)

private lemma boxAvg_add {L : Vec3} {f g : Vec3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, f s) +
        ((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, g s) =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, f s + g s := by
  rw [← mul_add, ← integral_add (integrableOn_centeredBox_of_continuous hf)
    (integrableOn_centeredBox_of_continuous hg)]

private lemma const_mul_boxAvg {L : Vec3} (c : ℂ) (f : Vec3 → ℂ) :
    c * ((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, f s) =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, c * f s := by
  rw [← mul_assoc, mul_comm c (Fourier.boxVolume L : ℂ)⁻¹, mul_assoc, ← integral_const_mul]

private lemma const_mul_sum_boxAvg {L : Vec3} (c : ℂ) {F : Fin 3 → Vec3 → ℂ}
    (hF : ∀ l, Continuous (F l)) :
    c * ∑ l : Fin 3, (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, F l s =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, c * ∑ l : Fin 3, F l s := by
  rw [← Finset.mul_sum, ← setIntegral_sum_three _ fun l ↦
    integrableOn_centeredBox_of_continuous (hF l), const_mul_boxAvg]

private lemma intervalIntegral_neg1_1_ofReal (f : ℝ → ℝ) :
    (∫ τ in (-1 : ℝ)..1, (f τ : ℂ)) = ((∫ τ in (-1 : ℝ)..1, f τ : ℝ) : ℂ) := by
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact integral_ofReal

private lemma integral_tau_half : (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ)) = 0 := by
  rw [intervalIntegral_neg1_1_ofReal]
  have hd : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 4) (τ / 2) τ :=
    fun τ _ ↦ by convert (hasDerivAt_pow 2 τ).div_const (4 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.div_const 2).intervalIntegrable (-1) 1)]; norm_num

private lemma boxFourierCoeff_intervalIntegral_eq {L : Vec3} {g : Vec3 × ℝ → ℝ}
    (hg : Continuous g) (m : Mode3) :
    Fourier.boxFourierCoeff L (fun s ↦ ((∫ τ in (-1 : ℝ)..1, g (s, τ) : ℝ) : ℂ)) m =
      ∫ τ in (-1 : ℝ)..1, Fourier.boxFourierCoeff L (fun s ↦ ((g (s, τ) : ℝ) : ℂ)) m := by
  have hint : IntegrableOn (fun p : Vec3 × ℝ ↦ star (Fourier.boxFourierMode L m p.1) *
      ((g p : ℝ) : ℂ)) (Fourier.centeredBox L ×ˢ Set.Ioc (-1 : ℝ) 1) :=
    ((((continuous_star.comp (Fourier.continuous_boxFourierMode L m)).comp continuous_fst).fun_mul
      (Complex.continuous_ofReal.comp hg)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (centeredBox_subset_Icc L) Set.Ioc_subset_Icc_self)
  rw [Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv,
    setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun _ _ ↦ by
      rw [smul_eq_mul, ← intervalIntegral_neg1_1_ofReal, ← intervalIntegral.integral_const_mul] ]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [MeasureTheory.integral_integral_swap (by rwa [Measure.prod_restrict, ← IntegrableOn]),
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
    simp [Fourier.boxFourierCoeff_def, real_smul]

private lemma continuous_cross_midpoint {B : Vec3 → Vec3}
    (hB : ∀ j, Continuous fun y ↦ B y j) (x : Vec3) (j : Fin 3) :
    Continuous fun p : Vec3 × ℝ ↦ (p.1 ⨯₃ B (fun i ↦ x i + p.1 i * p.2 / 2)) j := by
  have hs (k : Fin 3) := (continuous_apply k).comp (continuous_fst (X := Vec3) (Y := ℝ))
  have hBk (k : Fin 3) := (hB k).comp (continuous_midpoint x)
  fin_cases j <;>
    simpa [cross_apply] using ((hs _).fun_mul (hBk _)).fun_sub ((hs _).fun_mul (hBk _))

private lemma kernelHF_eq_boxFourierCoeff {ℏ : ℝ} (hℏ : ℏ ≠ 0) (L : Vec3) (B : Vec3 → Vec3)
    (x : Vec3) (m : Mode3) (τ : ℝ) (j : Fin 3) :
    kernelHF ℏ L B x m τ j = Fourier.boxFourierCoeff L
      (fun s ↦ (((s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) j : ℝ) : ℂ)) m := by
  rw [kernelHF_apply, Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv]
  exact boxAvg_congr fun _ ↦ by rw [exp_neg_div_hbar_eq_star_boxFourierMode hℏ, smul_eq_mul]

private lemma kernelDF_eq_neg_boxFourierCoeff {ℏ : ℝ} (hℏ : ℏ ≠ 0) (L : Vec3) (E : Vec3 → Vec3)
    (x : Vec3) (m : Mode3) (τ : ℝ) :
    kernelDF ℏ L E x m τ = -Fourier.boxFourierCoeff L
      (fun s ↦ ((∑ i : Fin 3, s i * E (fun j ↦ x j + s j * τ / 2) i : ℝ) : ℂ)) m := by
  rw [kernelDF_def, Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv]; congr 1
  exact boxAvg_congr fun _ ↦ by rw [exp_neg_div_hbar_eq_star_boxFourierMode hℏ, smul_eq_mul]

private lemma continuous_partialReal_of_contDiff {g : Vec3 → ℝ} (hg : ContDiff ℝ 1 g)
    (i : Fin 3) : Continuous (partialReal i g) := by
  rw [show partialReal i g = fun y ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
      (fderiv ℝ g y) from funext fun y ↦ partialReal_def i g y]
  exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hg.continuous_fderiv one_ne_zero)

private lemma hasFDerivAt_fst_of_contDiff {β α E : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : β × α → E} (hF : ContDiff ℝ 1 F) (x : β) (a : α) :
    HasFDerivAt (fun y ↦ F (y, a)) ((fderiv ℝ F (x, a)).comp (ContinuousLinearMap.inl ℝ β α)) x :=
  (hF.differentiable one_ne_zero (x, a)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const a x))

private lemma continuous_fderiv_fst {β α E : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : β × α → E} (hF : ContDiff ℝ 1 F) (x : β) :
    Continuous fun a ↦ fderiv ℝ (fun y ↦ F (y, a)) x := by
  simp_rw [fun a ↦ (hasFDerivAt_fst_of_contDiff hF x a).fderiv]
  exact ((ContinuousLinearMap.compL ℝ β (β × α) E).flip _).continuous.comp
    ((hF.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))

private lemma continuous_deriv_of_contDiff {α E : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × α → E} (hF : ContDiff ℝ 1 F) (t : ℝ) :
    Continuous fun a ↦ deriv (fun u ↦ F (u, a)) t := by
  rw [show (fun a ↦ deriv (fun u ↦ F (u, a)) t) = fun a ↦ ContinuousLinearMap.apply ℝ E
      ((1 : ℝ), (0 : α)) (fderiv ℝ F (t, a)) from funext fun a ↦ by
    rw [(hasFDerivAt_fst_of_contDiff hF t a).hasDerivAt.deriv]; rfl]
  exact (ContinuousLinearMap.apply ℝ E _).continuous.comp
    ((hF.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))

private lemma continuous_wilsonLinePhase_rel {ℏ : ℝ} (e : ℝ) {A : Vec3 → Vec3}
    (hA : ∀ j, Continuous fun y ↦ A y j) (x : Vec3) :
    Continuous fun s ↦ wilsonLinePhase ℏ e A x s := by
  simp_rw [wilsonLinePhase_def]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
    (continuous_fin3_sum fun i ↦ (continuous_apply i).fun_mul
      (continuous_intervalIntegral_of_continuous (f := fun s τ ↦ A (fun j ↦ x j + s j * τ / 2) i)
        ((hA i).comp (continuous_midpoint x))))))).cexp

private lemma continuous_wilsonLineFullPhase_rel {ℏ : ℝ} (e : ℝ) (L : Vec3) {A : Vec3 → Vec3}
    (hA : ∀ j, Continuous fun y ↦ A y j) (M : Mode3) (x : Vec3) :
    Continuous fun s ↦ wilsonLineFullPhase ℏ e L A M x s := by
  simp_rw [wilsonLineFullPhase_def]
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_fin3_sum fun i ↦
    (continuous_apply i).mul_const _).div_const ℏ))).cexp).mul
    (continuous_wilsonLinePhase_rel e hA x)

private lemma continuous_rhoCom_rel {ρ : Vec3 → Vec3 → ℂ} (hρ : Continuous (Function.uncurry ρ))
    (x : Vec3) : Continuous fun s ↦ rhoCom ρ x s := by
  simp_rw [rhoCom_def]; exact hρ.comp
    ((continuous_pi fun i ↦ continuous_const.add ((continuous_apply i).div_const 2)).prodMk
      (continuous_pi fun i ↦ continuous_const.sub ((continuous_apply i).div_const 2)))

private lemma contDiff_rhoCom_time {ρ : ℝ → Vec3 → Vec3 → ℂ}
    (hρt : ContDiff ℝ 1 (fun p : ℝ × (Vec3 × Vec3) ↦ ρ p.1 p.2.1 p.2.2)) (x : Vec3) :
    ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ rhoCom (ρ p.1) x p.2) := by
  simp_rw [rhoCom_def]
  exact hρt.comp (contDiff_fst.prodMk ((contDiff_pi.2 fun i ↦ contDiff_const.add
    (((contDiff_apply ℝ _ i).comp contDiff_snd).div_const 2)).prodMk (contDiff_pi.2 fun i ↦
    contDiff_const.sub (((contDiff_apply ℝ _ i).comp contDiff_snd).div_const 2))))

private lemma hasSum_boxFourierCoeff_const_mul_wilson {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) {L : Vec3}
    (hL : ∀ i, 0 < L i) {A : Vec3 → Vec3} (hA : ∀ j, Continuous fun y ↦ A y j)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : Continuous (Function.uncurry ρ)) (M : Mode3) (x : Vec3)
    (c : ℂ) {f : Vec3 → ℂ} (hf : Continuous f) :
    HasSum (fun m : Mode3 ↦ c * Fourier.boxFourierCoeff L f m * discreteWigner ℏ e L A ρ (M - m) x)
      ((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        c * f s * dressedRhoCom ℏ e L A ρ M x s) := by
  have h := (Fourier.hasSum_boxFourierCoeff_mul_prod hL (memLp_two_centeredBox_of_continuous hf)
    (memLp_two_centeredBox_of_continuous ((continuous_wilsonLinePhase_rel (ℏ := ℏ) e hA x).fun_mul
      (continuous_rhoCom_rel hρ x))) M).mul_left c
  rw [show c * Fourier.boxFourierCoeff L (fun s ↦ f s * (wilsonLinePhase ℏ e A x s *
        rhoCom ρ x s)) M = (Fourier.boxVolume L : ℂ)⁻¹ *
      ∫ s in Fourier.centeredBox L, c * f s * dressedRhoCom ℏ e L A ρ M x s by
    rw [Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv, const_mul_boxAvg]
    exact boxAvg_congr fun _ ↦ by
      rw [dressedRhoCom_def, wilsonLineFullPhase_def, exp_neg_div_hbar_eq_star_boxFourierMode hℏ,
        smul_eq_mul]; ring] at h
  refine h.congr_fun fun m ↦ ?_
  rw [discreteWigner_eq_boxFourierCoeff hℏ, Fourier.boxFourierCoeff_congrOn
    (fun s _ ↦ congrArg (wilsonLinePhase ℏ e A x s * ·) (rhoCom_def ρ x s).symm) (M - m), mul_assoc]

end BoxAnalysisHelpers

section ConvolutionIF

/-- Symmetry of `kernelIF` in the line parameters `η` and `τ`. -/
theorem kernelIF_comm (ℏ : ℝ) (L : Vec3) (B : Vec3 → Vec3) (x : Vec3) (m : Mode3) (η τ : ℝ) :
    kernelIF ℏ L B x m η τ = kernelIF ℏ L B x m τ η := by
  rw [kernelIF_def, kernelIF_def]; exact boxAvg_congr fun _ ↦ by rw [dotProduct_comm]

private lemma hasSum_kernelHF_coord {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec3} (hL : ∀ i, 0 < L i)
    {B : Vec3 → Vec3} (hB : ∀ j, Continuous fun y ↦ B y j) (x : Vec3) (m : Mode3) (η τ : ℝ)
    (j : Fin 3) :
    HasSum (fun k : Mode3 ↦ kernelHF ℏ L B x k η j * kernelHF ℏ L B x (m - k) τ j)
      (Fourier.boxFourierCoeff L (fun s ↦ (((s ⨯₃ B (fun i ↦ x i + s i * η / 2)) j : ℝ) : ℂ) *
        (((s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) j : ℝ) : ℂ)) m) := by
  have hmc (r : ℝ) : Continuous fun s : Vec3 ↦
      (((s ⨯₃ B (fun i ↦ x i + s i * r / 2)) j : ℝ) : ℂ) := Complex.continuous_ofReal.comp
    ((continuous_cross_midpoint hB x j).comp (continuous_id.prodMk continuous_const))
  exact (Fourier.hasSum_boxFourierCoeff_mul_prod hL (memLp_two_centeredBox_of_continuous (hmc η))
    (memLp_two_centeredBox_of_continuous (hmc τ)) m).congr_fun fun _ ↦ by
      rw [kernelHF_eq_boxFourierCoeff hℏ, kernelHF_eq_boxFourierCoeff hℏ]

/-- Discrete-momentum Fourier convolution identity `\eqref{IF}` (`main.tex:401–413`) expressing
`I^F(x, m, η, τ)` as the convolution `(H^F * H^F)` over integer modes `k : Mode3`. -/
theorem kernelIF_eq_discreteConvolution {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec3} (hL : ∀ i, 0 < L i)
    {B : Vec3 → Vec3} (hB : ∀ j, Continuous fun y ↦ B y j) (x : Vec3) (m : Mode3) (η τ : ℝ) :
    kernelIF ℏ L B x m η τ =
      ∑' k : Mode3, ∑ j : Fin 3, kernelHF ℏ L B x k η j * kernelHF ℏ L B x (m - k) τ j := by
  let p (j : Fin 3) (s : Vec3) : ℂ := (((s ⨯₃ B (fun i ↦ x i + s i * η / 2)) j : ℝ) : ℂ) *
    (((s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) j : ℝ) : ℂ)
  have hmc (j : Fin 3) (r : ℝ) : Continuous fun s : Vec3 ↦
      (((s ⨯₃ B (fun i ↦ x i + s i * r / 2)) j : ℝ) : ℂ) := Complex.continuous_ofReal.comp
    ((continuous_cross_midpoint hB x j).comp (continuous_id.prodMk continuous_const))
  rw [(hasSum_sum fun j _ ↦ hasSum_kernelHF_coord hℏ hL hB x m η τ j).tsum_eq,
    ← boxFourierCoeff_fin3_sum L p (fun j ↦ integrableOn_centeredBox_of_continuous
      ((hmc j η).mul (hmc j τ))) m,
    kernelIF_def, Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv]
  refine boxAvg_congr fun _ ↦ ?_; rw [exp_neg_div_hbar_eq_star_boxFourierMode hℏ, smul_eq_mul]
  congr 1; simp only [p, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Coordinate-sum form of the discrete convolution identity `\eqref{IF}`. -/
theorem kernelIF_eq_sum_discreteConvolution {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec3} (hL : ∀ i, 0 < L i)
    {B : Vec3 → Vec3} (hB : ∀ j, Continuous fun y ↦ B y j) (x : Vec3) (m : Mode3) (η τ : ℝ) :
    kernelIF ℏ L B x m η τ =
      ∑ j : Fin 3, ∑' k : Mode3, kernelHF ℏ L B x k η j * kernelHF ℏ L B x (m - k) τ j := by
  rw [kernelIF_eq_discreteConvolution hℏ hL hB x m η τ,
    Summable.tsum_finsetSum fun j _ ↦ (hasSum_kernelHF_coord hℏ hL hB x m η τ j).summable]

end ConvolutionIF

section DecoupledKineticDrift

/-- Differentiation of `discreteWigner` with respect to `x_l` commutes with integration over
`Fourier.centeredBox L`. -/
theorem partialCoord_discreteWigner_eq (ℏ e : ℝ) (L : Vec3) {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ 1 fun y ↦ A y j) {ρ : Vec3 → Vec3 → ℂ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (m : Mode3) (l : Fin 3) (x : Vec3) :
    partialCoord l (discreteWigner ℏ e L A ρ m) x =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ m y s) x := by
  have hcd := contDiff_dressedRhoCom ℏ e L hA hρ m
  have hfd := (hasFDerivAt_integral_of_contDiffOn (f := fun y s ↦ dressedRhoCom ℏ e L A ρ m y s)
    (x₀ := x) (u := Set.univ) (k := Set.Icc (fun i ↦ -(L i / 2)) (fun i ↦ L i / 2))
    Filter.univ_mem isCompact_Icc (volume_centeredBox_ne_top L) (centeredBox_subset_Icc L)
    hcd.contDiffOn).const_mul (Fourier.boxVolume L : ℂ)⁻¹
  have hint : IntegrableOn (fun s ↦ fderiv ℝ (fun y ↦ dressedRhoCom ℏ e L A ρ m y s) x)
      (Fourier.centeredBox L) := integrableOn_centeredBox_of_continuous (L := L)
    (continuous_fderiv_fst (F := fun p : Vec3 × Vec3 ↦ dressedRhoCom ℏ e L A ρ m p.1 p.2) hcd x)
  rw [show discreteWigner ℏ e L A ρ m = fun y ↦ (Fourier.boxVolume L : ℂ)⁻¹ *
      ∫ s in Fourier.centeredBox L, dressedRhoCom ℏ e L A ρ m y s from
    funext fun y ↦ discreteWigner_eq_boxVolume_inv_mul_integral_dressedRhoCom ℏ e L A ρ m y,
    partialCoord_def, hfd.fderiv, smul_apply, smul_eq_mul, ContinuousLinearMap.integral_apply hint]
  exact boxAvg_congr fun _ ↦ (partialCoord_def l _ x).symm

/-- Decoupled discrete-momentum right-hand side of `\eqref{Ddetailed}` (`main.tex:425–454`). -/
def kineticDriftRHS (ℏ mass e : ℝ) (L : Vec3) (B : Vec3 → Vec3) (M : Mode3)
    (fw : Mode3 → Vec3 → ℂ) (x : Vec3) : ℂ :=
  ∑' m : Mode3, (-(if m = 0 then
        ∑ l : Fin 3, ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ) * partialCoord l (fw (M - m)) x
      else 0) - ((e / (2 * mass) : ℝ) : ℂ) * ∑ l : Fin 3,
        (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF ℏ L B x m τ l) *
          partialCoord l (fw (M - m)) x +
      ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * (∑ l : Fin 3,
        (∫ τ in (-1 : ℝ)..1, kernelHF ℏ L B x m τ l) *
          ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ)) * fw (M - m) x +
      ((e : ℂ) ^ 2 / (4 * (mass : ℂ) * Complex.I * (ℏ : ℂ))) *
        (∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
          ((τ / 2 : ℝ) : ℂ) * kernelIF ℏ L B x m η τ) * fw (M - m) x)

/-- Defining formula for `kineticDriftRHS`. -/
theorem kineticDriftRHS_def (ℏ mass e : ℝ) (L : Vec3) (B : Vec3 → Vec3) (M : Mode3)
    (fw : Mode3 → Vec3 → ℂ) (x : Vec3) :
    kineticDriftRHS ℏ mass e L B M fw x = ∑' m : Mode3, (-(if m = 0 then ∑ l : Fin 3,
          ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ) * partialCoord l (fw (M - m)) x else 0) -
        ((e / (2 * mass) : ℝ) : ℂ) * ∑ l : Fin 3,
          (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF ℏ L B x m τ l) *
            partialCoord l (fw (M - m)) x + ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
          (∑ l : Fin 3, (∫ τ in (-1 : ℝ)..1, kernelHF ℏ L B x m τ l) *
            ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ)) * fw (M - m) x +
        ((e : ℂ) ^ 2 / (4 * (mass : ℂ) * Complex.I * (ℏ : ℂ))) * (∫ τ in (-1 : ℝ)..1,
          ∫ η in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelIF ℏ L B x m η τ) * fw (M - m) x) := by
  rw [kineticDriftRHS]

private lemma partialCoord_dressed_eq_star_mul {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) (L : Vec3)
    {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 1 fun y ↦ A y j) {ρ : Vec3 → Vec3 → ℂ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (M : Mode3) (l : Fin 3) (x s : Vec3) :
    partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x =
      star (Fourier.boxFourierMode L M s) *
        partialCoord l (fun y ↦ wilsonLinePhase ℏ e A y s * rhoCom ρ y s) x := by
  have hd : DifferentiableAt ℝ (fun y ↦ wilsonLinePhase ℏ e A y s * rhoCom ρ y s) x :=
    (((contDiff_wilsonLinePhase ℏ e hA).comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero x).mul (((contDiff_rhoCom hρ).comp
      (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x)
  rw [show (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) = fun y ↦ star (Fourier.boxFourierMode L M s) *
      (wilsonLinePhase ℏ e A y s * rhoCom ρ y s) from funext fun y ↦ by rw [dressedRhoCom_def,
        wilsonLineFullPhase_def, exp_neg_div_hbar_eq_star_boxFourierMode hℏ, mul_assoc],
    partialCoord_def, partialCoord_def, fderiv_const_mul hd, smul_apply, smul_eq_mul]

private lemma hasSum_kineticDriftRHS_of_kineticDriftIntegralDe {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (mass e : ℝ) {L : Vec3} (hL : ∀ i, 0 < L i) {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ 2 fun y ↦ A y j) {ρ : Vec3 → Vec3 → ℂ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (M : Mode3) (x : Vec3) :
    HasSum (fun m : Mode3 ↦ (-(if m = 0 then ∑ l : Fin 3,
          ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ) *
            partialCoord l (discreteWigner ℏ e L A ρ (M - m)) x else 0) -
        ((e / (2 * mass) : ℝ) : ℂ) * ∑ l : Fin 3,
          (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF ℏ L (curl3D A) x m τ l) *
            partialCoord l (discreteWigner ℏ e L A ρ (M - m)) x +
        ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
          (∑ l : Fin 3, (∫ τ in (-1 : ℝ)..1, kernelHF ℏ L (curl3D A) x m τ l) *
            ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ)) *
          discreteWigner ℏ e L A ρ (M - m) x +
        ((e : ℂ) ^ 2 / (4 * (mass : ℂ) * Complex.I * (ℏ : ℂ))) *
          (∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
            ((τ / 2 : ℝ) : ℂ) * kernelIF ℏ L (curl3D A) x m η τ) *
          discreteWigner ℏ e L A ρ (M - m) x))
      (kineticDriftIntegralDe ℏ mass e L A ρ M x) := by
  have hA1 : ∀ j, ContDiff ℝ 1 fun y ↦ A y j := fun j ↦ (hA j).of_le (by norm_num)
  let B := curl3D A
  have hB : ∀ k, Continuous fun y ↦ B y k := fun k ↦ by
    have hpr (i j : Fin 3) := continuous_partialReal_of_contDiff (hA1 j) i
    fin_cases k <;> simp only [B, curl3D_apply, Fin.isValue] <;> exact (hpr _ _).fun_sub (hpr _ _)
  let dp (l : Fin 3) : ℂ := ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ)
  let c2 : ℂ := ((e / (2 * mass) : ℝ) : ℂ)
  let c3 : ℂ := ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ)))
  let c4 : ℂ := ((e : ℂ) ^ 2 / (4 * (mass : ℂ) * Complex.I * (ℏ : ℂ)))
  let dΨ (l : Fin 3) (s : Vec3) := partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x
  let Ψ (s : Vec3) := dressedRhoCom ℏ e L A ρ M x s
  let dW0 (l : Fin 3) (s : Vec3) :=
    partialCoord l (fun y ↦ wilsonLinePhase ℏ e A y s * rhoCom ρ y s) x
  have hds_cont (l : Fin 3) : Continuous (dW0 l) := by
    simp_rw [dW0, partialCoord_def]
    exact (ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
      (continuous_fderiv_fst ((contDiff_wilsonLinePhase ℏ e hA1).mul (contDiff_rhoCom hρ)) x)
  have hdx_cont (l : Fin 3) : Continuous (dΨ l) := by
    simp_rw [dΨ, fun s ↦ partialCoord_dressed_eq_star_mul hℏ e L hA1 hρ M l x s]
    exact (continuous_star.comp (Fourier.continuous_boxFourierMode L M)).mul (hds_cont l)
  have hdressed_cont : Continuous Ψ := ((contDiff_dressedRhoCom ℏ e L hA1 hρ M).comp
    ((contDiff_const (c := x)).prodMk contDiff_id)).continuous
  have hcr (l : Fin 3) := continuous_cross_midpoint hB x l
  let f2 (l : Fin 3) (s : Vec3) : ℂ :=
    ((∫ τ in (-1 : ℝ)..1, (τ / 2) * (s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) l : ℝ) : ℂ)
  let f3 (l : Fin 3) (s : Vec3) : ℂ :=
    ((∫ τ in (-1 : ℝ)..1, (s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) l : ℝ) : ℂ)
  let f4 (s : Vec3) : ℂ := ((∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, (τ / 2) *
    ((s ⨯₃ B (fun i ↦ x i + s i * η / 2)) ⬝ᵥ (s ⨯₃ B (fun i ↦ x i + s i * τ / 2))) : ℝ) : ℂ)
  have hker2_cont (l : Fin 3) : Continuous (f2 l) := Complex.continuous_ofReal.comp
    (continuous_intervalIntegral_of_continuous ((continuous_snd.div_const 2).fun_mul (hcr l)))
  have hker3_cont (l : Fin 3) : Continuous (f3 l) :=
    Complex.continuous_ofReal.comp (continuous_intervalIntegral_of_continuous (hcr l))
  have hker4_in : Continuous fun p : Vec3 × ℝ ↦ ∫ η in (-1 : ℝ)..1, (p.2 / 2) *
      ((p.1 ⨯₃ B (fun i ↦ x i + p.1 i * η / 2)) ⬝ᵥ
        (p.1 ⨯₃ B (fun i ↦ x i + p.1 i * p.2 / 2))) :=
    continuous_intervalIntegral_of_continuous <| by
      simp only [Function.uncurry_def, dotProduct]
      exact ((continuous_snd.comp continuous_fst).div_const 2).fun_mul (continuous_fin3_sum fun j ↦
        ((hcr j).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).fun_mul
          ((hcr j).comp continuous_fst))
  have hker4_cont : Continuous f4 :=
    Complex.continuous_ofReal.comp (continuous_intervalIntegral_of_continuous hker4_in)
  have hs1 : HasSum (fun m : Mode3 ↦ -(if m = 0 then
          ∑ l : Fin 3, dp l * partialCoord l (discreteWigner ℏ e L A ρ (M - m)) x else 0))
        ((Fourier.boxVolume L : ℂ)⁻¹ *
          ∫ s in Fourier.centeredBox L, -(∑ l : Fin 3, dp l * dΨ l s)) := by
    have h0 : -(∑ l : Fin 3, dp l * partialCoord l (discreteWigner ℏ e L A ρ M) x) =
        (Fourier.boxVolume L : ℂ)⁻¹ *
          ∫ s in Fourier.centeredBox L, -(∑ l : Fin 3, dp l * dΨ l s) := by
      rw [integral_neg, setIntegral_sum_three (fun l s ↦ dp l * dΨ l s) fun l ↦
          integrableOn_centeredBox_of_continuous (continuous_const.mul (hdx_cont l)),
        mul_neg, Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun l _ ↦ by
        rw [integral_const_mul, ← mul_assoc, mul_comm (Fourier.boxVolume L : ℂ)⁻¹ (dp l),
          mul_assoc, ← partialCoord_discreteWigner_eq ℏ e L hA1 hρ M l x])
    exact (hasSum_ite_eq (0 : Mode3) _).congr_fun fun m ↦ by by_cases hm : m = 0 <;> simp [hm, h0]
  have hs2 : HasSum (fun m : Mode3 ↦ -(c2 * ∑ l : Fin 3,
          (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF ℏ L B x m τ l) *
            partialCoord l (discreteWigner ℏ e L A ρ (M - m)) x))
        ((Fourier.boxVolume L : ℂ)⁻¹ *
          ∫ s in Fourier.centeredBox L, -(c2 * ∑ l : Fin 3, f2 l s * dΨ l s)) := by
    have hs2_l (l : Fin 3) : HasSum (fun m : Mode3 ↦ (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) *
          kernelHF ℏ L B x m τ l) * partialCoord l (discreteWigner ℏ e L A ρ (M - m)) x)
        ((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, f2 l s * dΨ l s) := by
      have h := Fourier.hasSum_boxFourierCoeff_mul_prod hL
        (memLp_two_centeredBox_of_continuous (hker2_cont l))
        (memLp_two_centeredBox_of_continuous (hds_cont l)) M
      rw [show Fourier.boxFourierCoeff L (fun s ↦ f2 l s * dW0 l s) M =
          (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, f2 l s * dΨ l s by
        rw [Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv]
        exact boxAvg_congr fun s ↦ by
          rw [show dΨ l s = star (Fourier.boxFourierMode L M s) * dW0 l s from
            partialCoord_dressed_eq_star_mul hℏ e L hA1 hρ M l x s, smul_eq_mul]; ring] at h
      refine h.congr_fun fun m ↦ ?_
      rw [show Fourier.boxFourierCoeff L (f2 l) m =
            ∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF ℏ L B x m τ l by
          rw [boxFourierCoeff_intervalIntegral_eq ((continuous_snd.div_const 2).fun_mul (hcr l)) m]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [kernelHF_eq_boxFourierCoeff hℏ, ← smul_eq_mul, ← Fourier.boxFourierCoeff_smul]
          exact Fourier.boxFourierCoeff_congrOn (fun _ _ ↦ by simp [smul_eq_mul]) m,
        show Fourier.boxFourierCoeff L (dW0 l) (M - m) =
            partialCoord l (discreteWigner ℏ e L A ρ (M - m)) x by
          rw [partialCoord_discreteWigner_eq ℏ e L hA1 hρ (M - m) l x, Fourier.boxFourierCoeff_def,
            real_smul, Complex.ofReal_inv]
          exact boxAvg_congr fun s ↦ by
            rw [partialCoord_dressed_eq_star_mul hℏ e L hA1 hρ (M - m) l x s, smul_eq_mul] ]
    have heq := const_mul_sum_boxAvg (L := L) (-c2) fun l ↦ (hker2_cont l).fun_mul (hdx_cont l)
    simp_rw [neg_mul] at heq; exact heq ▸ ((hasSum_sum fun l _ ↦ hs2_l l).mul_left c2).neg
  have hs3 : HasSum (fun m : Mode3 ↦ c3 * (∑ l : Fin 3,
          (∫ τ in (-1 : ℝ)..1, kernelHF ℏ L B x m τ l) * dp l) *
            discreteWigner ℏ e L A ρ (M - m) x)
        ((Fourier.boxVolume L : ℂ)⁻¹ *
          ∫ s in Fourier.centeredBox L, c3 * ∑ l : Fin 3, f3 l s * dp l * Ψ s) := by
    have hs3_l (l : Fin 3) : HasSum (fun m : Mode3 ↦ (∫ τ in (-1 : ℝ)..1,
          kernelHF ℏ L B x m τ l) * dp l * discreteWigner ℏ e L A ρ (M - m) x)
        ((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, f3 l s * dp l * Ψ s) := by
      have h := hasSum_boxFourierCoeff_const_mul_wilson hℏ e hL (fun j ↦ (hA1 j).continuous)
        hρ.continuous M x (dp l) (hker3_cont l)
      rw [show (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, dp l * f3 l s * Ψ s =
          (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, f3 l s * dp l * Ψ s from
        boxAvg_congr fun _ ↦ by ring] at h
      exact h.congr_fun fun m ↦ by
        rw [show Fourier.boxFourierCoeff L (f3 l) m = ∫ τ in (-1 : ℝ)..1, kernelHF ℏ L B x m τ l
          from (boxFourierCoeff_intervalIntegral_eq (hcr l) m).trans
            (intervalIntegral.integral_congr fun τ _ ↦ (kernelHF_eq_boxFourierCoeff hℏ ..).symm)]
        ring
    exact ((const_mul_sum_boxAvg (L := L) c3 fun l ↦ ((hker3_cont l).mul_const (dp l)).fun_mul
      hdressed_cont) ▸ ((hasSum_sum fun l _ ↦ hs3_l l).mul_left c3)).congr_fun fun _ ↦ by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hs4 : HasSum (fun m : Mode3 ↦ c4 * (∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
          ((τ / 2 : ℝ) : ℂ) * kernelIF ℏ L B x m η τ) * discreteWigner ℏ e L A ρ (M - m) x)
        ((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, c4 * f4 s * Ψ s) := by
    refine (hasSum_boxFourierCoeff_const_mul_wilson hℏ e hL (fun j ↦ (hA1 j).continuous)
      hρ.continuous M x c4 hker4_cont).congr_fun fun m ↦ ?_
    congr 2; rw [boxFourierCoeff_intervalIntegral_eq hker4_in m]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hdot : Continuous fun p : Vec3 × ℝ ↦ (τ / 2) * ((p.1 ⨯₃ B (fun i ↦ x i + p.1 i *
          p.2 / 2)) ⬝ᵥ (p.1 ⨯₃ B (fun i ↦ x i + p.1 i * τ / 2))) := by
      simp only [dotProduct]; exact continuous_const.mul (continuous_fin3_sum fun j ↦
        (hcr j).fun_mul ((hcr j).comp (continuous_fst.prodMk continuous_const)))
    rw [boxFourierCoeff_intervalIntegral_eq hdot m]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [kernelIF_def, Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv,
      const_mul_boxAvg ((τ / 2 : ℝ) : ℂ)]
    exact boxAvg_congr fun _ ↦ by
      rw [exp_neg_div_hbar_eq_star_boxFourierMode hℏ, smul_eq_mul]; push_cast; ring
  have hc1 : Continuous fun s ↦ -(∑ l : Fin 3, dp l * dΨ l s) :=
    (continuous_fin3_sum fun l ↦ continuous_const.mul (hdx_cont l)).neg
  have hc2 : Continuous fun s ↦ -(c2 * ∑ l : Fin 3, f2 l s * dΨ l s) :=
    (continuous_const.mul (continuous_fin3_sum fun l ↦ (hker2_cont l).fun_mul (hdx_cont l))).neg
  have hc3 : Continuous fun s ↦ c3 * ∑ l : Fin 3, f3 l s * dp l * Ψ s := continuous_const.mul
    (continuous_fin3_sum fun l ↦ ((hker3_cont l).mul_const _).fun_mul hdressed_cont)
  have hc4 : Continuous fun s ↦ c4 * f4 s * Ψ s :=
    (continuous_const.mul hker4_cont).fun_mul hdressed_cont
  have htot := ((hs1.add hs2).add hs3).add hs4
  rw [boxAvg_add hc1 hc2, boxAvg_add (hc1.fun_add hc2) hc3,
    boxAvg_add ((hc1.fun_add hc2).fun_add hc3) hc4,
    show (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, _ =
        kineticDriftIntegralDe ℏ mass e L A ρ M x from by
      rw [kineticDriftIntegralDe_def]; exact boxAvg_congr fun _ ↦ by
        dsimp only [c2, c3, c4, dp, f2, f3, f4, dΨ, Ψ, B]; ring] at htot
  exact htot.congr_fun fun _ ↦ by dsimp only [c2, c3, c4, dp, B]; ring

/-- Decoupled discrete-momentum identity `\eqref{Ddetailed}` (`main.tex:420–455`):
`kineticDriftIntegralDe = kineticDriftRHS`. -/
theorem kineticDriftIntegralDe_eq_discreteSum {ℏ : ℝ} (hℏ : ℏ ≠ 0) (mass e : ℝ) {L : Vec3}
    (hL : ∀ i, 0 < L i) {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 2 fun y ↦ A y j)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (M : Mode3) (x : Vec3) :
    kineticDriftIntegralDe ℏ mass e L A ρ M x =
      kineticDriftRHS ℏ mass e L (curl3D A) M (discreteWigner ℏ e L A ρ) x := by
  rw [kineticDriftRHS_def]
  exact (hasSum_kineticDriftRHS_of_kineticDriftIntegralDe hℏ mass e hL hA hρ M x).tsum_eq.symm

end DecoupledKineticDrift

section TimeDerivAndPotential

/-- Potential-energy box integral `{\cal P}` (`\eqref{calP}`, `main.tex:460–474`). -/
def calPIntegral (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (V : Vec3 → ℝ)
    (ρ : Vec3 → Vec3 → ℂ) (M : Mode3) (x : Vec3) : ℂ :=
  (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, wilsonLineFullPhase ℏ e L A M x s *
    (-(Complex.I * (ℏ : ℂ))⁻¹ *
      ((V (fun i ↦ x i + s i / 2) - V (fun i ↦ x i - s i / 2) : ℝ) : ℂ) * rhoCom ρ x s)

/-- Defining formula for `calPIntegral`. -/
theorem calPIntegral_def (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (V : Vec3 → ℝ)
    (ρ : Vec3 → Vec3 → ℂ) (M : Mode3) (x : Vec3) :
    calPIntegral ℏ e L A V ρ M x = (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
      wilsonLineFullPhase ℏ e L A M x s * (-(Complex.I * (ℏ : ℂ))⁻¹ * ((V (fun i ↦ x i + s i / 2) -
        V (fun i ↦ x i - s i / 2) : ℝ) : ℂ) * rhoCom ρ x s) := by rw [calPIntegral]

private lemma hasSum_calPIntegral {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) {L : Vec3} (hL : ∀ i, 0 < L i)
    {A : Vec3 → Vec3} (hA : ∀ j, Continuous fun y ↦ A y j) {V : Vec3 → ℝ} (hV : Continuous V)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : Continuous (Function.uncurry ρ)) (M : Mode3) (x : Vec3) :
    HasSum (fun m : Mode3 ↦ discreteWignerPotential ℏ L V m x * discreteWigner ℏ e L A ρ (M - m) x)
      (calPIntegral ℏ e L A V ρ M x) := by
  let fP (s : Vec3) : ℂ := (Complex.I * (ℏ : ℂ))⁻¹ *
    ((V (fun i ↦ x i - s i / 2) - V (fun i ↦ x i + s i / 2) : ℝ) : ℂ)
  have hfP : Continuous fP := continuous_const.mul (Complex.continuous_ofReal.comp
    ((hV.comp (continuous_pi fun i ↦ continuous_const.sub ((continuous_apply i).div_const 2))).sub
      (hV.comp (continuous_pi fun i ↦ continuous_const.add ((continuous_apply i).div_const 2)))))
  have h := hasSum_boxFourierCoeff_const_mul_wilson hℏ e hL hA hρ M x 1 hfP
  rw [show (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
      1 * fP s * dressedRhoCom ℏ e L A ρ M x s = calPIntegral ℏ e L A V ρ M x by
    rw [calPIntegral_def]; exact boxAvg_congr fun _ ↦ by
      rw [dressedRhoCom_def]; dsimp only [fP]; push_cast; ring] at h
  refine h.congr_fun fun m ↦ ?_
  rw [one_mul, show Fourier.boxFourierCoeff L fP m = discreteWignerPotential ℏ L V m x by
    rw [Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv, discreteWignerPotential_def,
      mul_inv, mul_assoc]; congr 1; rw [← integral_const_mul]
    exact setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun _ _ ↦ by
      rw [← exp_neg_div_hbar_eq_star_boxFourierMode hℏ, smul_eq_mul]; dsimp only [fP]; ring]

/-- Discrete-momentum convolution identity `\eqref{calP}` (`main.tex:460–474`). -/
theorem calPIntegral_eq_tsum_discreteWignerPotential {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) {L : Vec3}
    (hL : ∀ i, 0 < L i) {A : Vec3 → Vec3} (hA : ∀ j, Continuous fun y ↦ A y j)
    {V : Vec3 → ℝ} (hV : Continuous V) {ρ : Vec3 → Vec3 → ℂ}
    (hρ : Continuous (Function.uncurry ρ)) (M : Mode3) (x : Vec3) :
    calPIntegral ℏ e L A V ρ M x =
      ∑' m : Mode3, discreteWignerPotential ℏ L V m x * discreteWigner ℏ e L A ρ (M - m) x :=
  (hasSum_calPIntegral hℏ e hL hA hV hρ M x).tsum_eq.symm

private lemma contDiff_dressedRhoCom_time (ℏ e : ℝ) (L : Vec3) {A : ℝ → Vec3 → Vec3}
    (hAt : ∀ j, ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ A p.1 p.2 j)) {ρ : ℝ → Vec3 → Vec3 → ℂ}
    (hρt : ContDiff ℝ 1 (fun p : ℝ × (Vec3 × Vec3) ↦ ρ p.1 p.2.1 p.2.2)) (M : Mode3) (x : Vec3) :
    ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ dressedRhoCom ℏ e L (A p.1) (ρ p.1) M x p.2) := by
  have hexp : ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ Complex.exp (-Complex.I *
      (((∑ i : Fin 3, p.2 i * discreteMomentum ℏ L M i) / ℏ : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((ContDiff.sum fun i _ ↦
      ((contDiff_apply ℝ _ i).comp contDiff_snd).mul contDiff_const).div_const ℏ))).cexp
  have hγ : ContDiff ℝ 1 (fun q : (ℝ × Vec3) × ℝ ↦ (q.1.1, fun i ↦ x i + q.1.2 i * q.2 / 2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.2 fun i ↦ contDiff_const.add
      ((((contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_fst)).mul contDiff_snd).div_const
        2))
  have hW : ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ wilsonLinePhase ℏ e (A p.1) x p.2) := by
    simp_rw [wilsonLinePhase_def]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (ContDiff.sum
      fun j _ ↦ ((contDiff_apply ℝ _ j).comp contDiff_snd).mul
        (((hAt j).comp hγ).parametric_intervalIntegral))))).cexp
  simp_rw [dressedRhoCom_def, wilsonLineFullPhase_def]
  exact (hexp.mul hW).mul (contDiff_rhoCom_time hρt x)

/-- Time-derivative integral identity `\eqref{rhs}` (`main.tex:478–500`). -/
theorem rhsTimeDerivIntegral_eq_sub {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) (L : Vec3)
    {A : ℝ → Vec3 → Vec3} (hAt : ∀ j, ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ A p.1 p.2 j))
    {ρ : ℝ → Vec3 → Vec3 → ℂ}
    (hρt : ContDiff ℝ 1 (fun p : ℝ × (Vec3 × Vec3) ↦ ρ p.1 p.2.1 p.2.2))
    (M : Mode3) (t : ℝ) (x : Vec3) :
    (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        wilsonLineFullPhase ℏ e L (A t) M x s * deriv (fun u ↦ rhoCom (ρ u) x s) t =
      deriv (fun u ↦ discreteWigner ℏ e L (A u) (ρ u) M x) t -
        ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * (Fourier.boxVolume L : ℂ)⁻¹ *
          ∫ s in Fourier.centeredBox L, ((∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3,
              s j * deriv (fun u ↦ A u (fun i ↦ x i + s i * τ / 2) j) t : ℝ) : ℂ) *
            dressedRhoCom ℏ e L (A t) (ρ t) M x s := by
  have hF := contDiff_dressedRhoCom_time ℏ e L hAt hρt M x
  have hrho_cd := contDiff_rhoCom_time hρt x
  let cE : ℂ := (e : ℂ) / (2 * Complex.I * (ℏ : ℂ))
  let dA (s : Vec3) : ℝ :=
    ∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3, s j * deriv (fun u ↦ A u (fun i ↦ x i + s i * τ / 2) j) t
  have hderiv_w : deriv (fun u ↦ discreteWigner ℏ e L (A u) (ρ u) M x) t =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        deriv (fun v ↦ dressedRhoCom ℏ e L (A v) (ρ v) M x s) t := by
    have hfd := (hasFDerivAt_integral_of_contDiffOn (f := fun u s ↦ dressedRhoCom ℏ e L (A u)
      (ρ u) M x s) (x₀ := t) (u := Set.univ) (k := Set.Icc (fun i ↦ -(L i / 2))
      (fun i ↦ L i / 2)) Filter.univ_mem isCompact_Icc (volume_centeredBox_ne_top L)
      (centeredBox_subset_Icc L) hF.contDiffOn).hasDerivAt
    rw [ContinuousLinearMap.integral_apply (integrableOn_centeredBox_of_continuous
      (continuous_fderiv_fst hF t)) 1] at hfd
    simp_rw [discreteWigner_eq_boxVolume_inv_mul_integral_dressedRhoCom]
    exact ((hfd.congr_deriv (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L)
      fun _ _ ↦ (fderiv_eq_smul_deriv (1 : ℝ)).trans (one_smul _ _))).const_mul _).deriv
  have hA_dcont (j : Fin 3) : Continuous fun p : Vec3 × ℝ ↦
      deriv (fun u ↦ A u (fun i ↦ x i + p.1 i * p.2 / 2) j) t :=
    continuous_deriv_of_contDiff (F := fun q : ℝ × (Vec3 × ℝ) ↦
      A q.1 (fun i ↦ x i + q.2.1 i * q.2.2 / 2) j) ((hAt j).comp (contDiff_fst.prodMk
      (contDiff_pi.2 fun i ↦ contDiff_const.add ((((contDiff_apply ℝ _ i).comp
        (contDiff_fst.comp contDiff_snd)).mul (contDiff_snd.comp contDiff_snd)).div_const 2)))) t
  have hpt (s : Vec3) : deriv (fun v ↦ dressedRhoCom ℏ e L (A v) (ρ v) M x s) t =
      cE * (dA s : ℂ) * dressedRhoCom ℏ e L (A t) (ρ t) M x s +
        wilsonLineFullPhase ℏ e L (A t) M x s * deriv (fun u ↦ rhoCom (ρ u) x s) t := by
    have hd_j (j : Fin 3) : HasDerivAt (fun v ↦ ∫ τ in (-1 : ℝ)..1,
          A v (fun i ↦ x i + s i * τ / 2) j)
        (∫ τ in (-1 : ℝ)..1, deriv (fun v ↦ A v (fun i ↦ x i + s i * τ / 2) j) t) t := by
      have hg : ContDiff ℝ 1 fun q : ℝ × ℝ ↦ A q.1 (fun i ↦ x i + s i * q.2 / 2) j :=
        (hAt j).comp (contDiff_fst.prodMk (contDiff_pi.2 fun i ↦
          contDiff_const.add ((contDiff_const.mul contDiff_snd).div_const 2)))
      have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
        (f := fun u τ ↦ A u (fun i ↦ x i + s i * τ / 2) j) (x₀ := t) (u := Set.univ)
        Filter.univ_mem (a := (-1 : ℝ)) (b := 1) hg.contDiffOn).hasDerivAt
      rw [intervalIntegral.integral_of_le (by norm_num), ContinuousLinearMap.integral_apply
        ((continuous_fderiv_fst hg t).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) 1,
        ← intervalIntegral.integral_of_le (by norm_num)] at hfd
      exact hfd.congr_deriv (intervalIntegral.integral_congr fun _ _ ↦
        (fderiv_eq_smul_deriv (1 : ℝ)).trans (one_smul _ _))
    have hdA_int : (∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1,
          deriv (fun u ↦ A u (fun i ↦ x i + s i * τ / 2) j) t) = dA s := by
      dsimp only [dA]; rw [intervalIntegral_fin3_sum (f := fun j τ ↦ s j * deriv (fun u ↦ A u
        (fun i ↦ x i + s i * τ / 2) j) t) fun j ↦ (continuous_const.mul ((hA_dcont j).comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable (-1) 1]
      exact Finset.sum_congr rfl fun _ _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    have hd_sum := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hd_j j).const_mul (s j)).const_mul (e / (2 * ℏ))
    have hd_W : HasDerivAt (fun v ↦ wilsonLinePhase ℏ e (A v) x s)
        (cE * (dA s : ℂ) * wilsonLinePhase ℏ e (A t) x s) t := by
      simp_rw [wilsonLinePhase_def]; refine (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        hd_sum).const_mul (-Complex.I)).cexp).congr_deriv ?_
      rw [← hdA_int]; simp only [Function.comp_apply, Complex.ofRealCLM_apply, cE]
      push_cast; field_simp [Complex.ofReal_ne_zero.2 hℏ]; ring_nf; simp [Complex.I_sq]
    have hrho_d := (hasFDerivAt_fst_of_contDiff hrho_cd t s).hasDerivAt
    have hd_prod := (hd_W.const_mul (Complex.exp (-Complex.I * (((∑ i : Fin 3, s i *
      discreteMomentum ℏ L M i) / ℏ : ℝ) : ℂ)))).fun_mul (hrho_d.deriv ▸ hrho_d)
    simp_rw [dressedRhoCom_def, wilsonLineFullPhase_def]; rw [hd_prod.deriv]; ring
  have hA_cont : Continuous fun s ↦ cE * (dA s : ℂ) * dressedRhoCom ℏ e L (A t) (ρ t) M x s :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_intervalIntegral_of_continuous
      (continuous_fin3_sum fun j ↦ ((continuous_apply j : Continuous fun s : Vec3 ↦ s j).comp
        continuous_fst).fun_mul (hA_dcont j))))).fun_mul
      (hF.comp ((contDiff_const (c := t)).prodMk contDiff_id)).continuous
  have hdt_cont : Continuous fun s ↦
      wilsonLineFullPhase ℏ e L (A t) M x s * deriv (fun u ↦ rhoCom (ρ u) x s) t :=
    (continuous_wilsonLineFullPhase_rel (ℏ := ℏ) e L (fun j ↦
      (hAt j).continuous.comp (continuous_const.prodMk continuous_id)) M x).fun_mul
      (continuous_deriv_of_contDiff hrho_cd t)
  rw [hderiv_w, setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ hpt s,
    integral_add (integrableOn_centeredBox_of_continuous hA_cont)
      (integrableOn_centeredBox_of_continuous hdt_cont), mul_add,
    show cE * (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        (dA s : ℂ) * dressedRhoCom ℏ e L (A t) (ρ t) M x s = (Fourier.boxVolume L : ℂ)⁻¹ *
      ∫ s in Fourier.centeredBox L, cE * (dA s : ℂ) * dressedRhoCom ℏ e L (A t) (ρ t) M x s from by
      rw [mul_assoc cE, const_mul_boxAvg]; exact boxAvg_congr fun _ ↦ (mul_assoc _ _ _).symm]; ring

/-- Scalar-potential cancellation identity `\eqref{phiV}` (`main.tex:506–515`). -/
theorem wilsonLine_scalarPotential_eq_sub {e : ℝ} {φ V : Vec3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hV : ∀ y, V y = e * φ y) (x s : Vec3) :
    (e / 2) * ∫ τ in (-1 : ℝ)..1,
        ∑ i : Fin 3, s i * partialReal i φ (fun j ↦ x j + s j * τ / 2) =
      V (fun i ↦ x i + s i / 2) - V (fun i ↦ x i - s i / 2) := by
  have hi (i : Fin 3) : IntervalIntegrable
      (fun τ : ℝ ↦ s i * partialReal i φ (fun j ↦ x j + s j * τ / 2)) volume (-1) 1 :=
    (continuous_const.mul ((continuous_partialReal_of_contDiff hφ i).comp (continuous_pi fun j ↦
      continuous_const.add ((continuous_const.mul continuous_id).div_const 2)))).intervalIntegrable
      (-1) 1
  rw [intervalIntegral_fin3_sum hi, show (∑ i : Fin 3, ∫ τ in (-1 : ℝ)..1,
        s i * partialReal i φ (fun j ↦ x j + s j * τ / 2)) = ∑ i : Fin 3, s i *
      ∫ τ in (-1 : ℝ)..1, fderiv ℝ φ (fun j ↦ x j + s j * τ / 2) (Pi.single i 1) from
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [intervalIntegral.integral_const_mul]; simp [partialReal_def],
    integral_line_grad_eq_sub hφ x s, hV, hV]; ring

/-- Right-hand side box integral `{\cal T}` (`\eqref{generic2}`, `\eqref{tau}`,
`main.tex:458–530`). -/
def mathcalTIntegral (ℏ e : ℝ) (L : Vec3) (A : ℝ → Vec3 → Vec3) (V : ℝ → Vec3 → ℝ)
    (ρ : ℝ → Vec3 → Vec3 → ℂ) (M : Mode3) (t : ℝ) (x : Vec3) : ℂ :=
  (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    wilsonLineFullPhase ℏ e L (A t) M x s * (-(Complex.I * (ℏ : ℂ))⁻¹ *
      ((V t (fun i ↦ x i + s i / 2) - V t (fun i ↦ x i - s i / 2) : ℝ) : ℂ) *
      rhoCom (ρ t) x s + deriv (fun u ↦ rhoCom (ρ u) x s) t)

/-- Defining formula for `mathcalTIntegral`. -/
theorem mathcalTIntegral_def (ℏ e : ℝ) (L : Vec3) (A : ℝ → Vec3 → Vec3) (V : ℝ → Vec3 → ℝ)
    (ρ : ℝ → Vec3 → Vec3 → ℂ) (M : Mode3) (t : ℝ) (x : Vec3) :
    mathcalTIntegral ℏ e L A V ρ M t x =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        wilsonLineFullPhase ℏ e L (A t) M x s * (-(Complex.I * (ℏ : ℂ))⁻¹ *
          ((V t (fun i ↦ x i + s i / 2) - V t (fun i ↦ x i - s i / 2) : ℝ) : ℂ) *
          rhoCom (ρ t) x s + deriv (fun u ↦ rhoCom (ρ u) x s) t) := by rw [mathcalTIntegral]

private lemma hasSum_mathcalT_electric {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) {L : Vec3} (hL : ∀ i, 0 < L i)
    {A : ℝ → Vec3 → Vec3} (hAt : ∀ j, ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ A p.1 p.2 j)) (t : ℝ)
    {φ : ℝ → Vec3 → ℝ} (hφ : ContDiff ℝ 1 (φ t)) {E : ℝ → Vec3 → Vec3}
    (hE : ∀ j, Continuous fun y ↦ E t y j) {V : ℝ → Vec3 → ℝ} (hV : ∀ y, V t y = e * φ t y)
    (hMaxw : ∀ y i, -deriv (fun u ↦ A u y i) t = partialReal i (φ t) y + E t y i)
    {ρ : ℝ → Vec3 → Vec3 → ℂ}
    (hρt : ContDiff ℝ 1 (fun p : ℝ × (Vec3 × Vec3) ↦ ρ p.1 p.2.1 p.2.2)) (M : Mode3) (x : Vec3) :
    HasSum (fun m : Mode3 ↦ ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
        (∫ τ in (-1 : ℝ)..1, kernelDF ℏ L (E t) x m τ) *
        discreteWigner ℏ e L (A t) (ρ t) (M - m) x)
      (deriv (fun u ↦ discreteWigner ℏ e L (A u) (ρ u) M x) t -
        mathcalTIntegral ℏ e L A V ρ M t x) := by
  have hA_cont (j : Fin 3) : Continuous fun y ↦ A t y j :=
    (hAt j).continuous.comp (continuous_const.prodMk continuous_id)
  have hΦ_cont := continuous_wilsonLineFullPhase_rel (ℏ := ℏ) e L hA_cont M x
  have hρ_cont_t : Continuous (Function.uncurry (ρ t)) :=
    hρt.continuous.comp (continuous_const.prodMk continuous_id)
  have hV_cont : Continuous (V t) :=
    (continuous_const.mul hφ.continuous).congr fun y ↦ (hV y).symm
  have hsplit : mathcalTIntegral ℏ e L A V ρ M t x = calPIntegral ℏ e L (A t) (V t) (ρ t) M x +
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        wilsonLineFullPhase ℏ e L (A t) M x s * deriv (fun u ↦ rhoCom (ρ u) x s) t := by
    have hVc : Continuous fun s : Vec3 ↦ -(Complex.I * (ℏ : ℂ))⁻¹ *
        ((V t (fun i ↦ x i + s i / 2) - V t (fun i ↦ x i - s i / 2) : ℝ) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp ((hV_cont.comp (continuous_pi fun i ↦
        continuous_const.add ((continuous_apply i).div_const 2))).sub (hV_cont.comp
          (continuous_pi fun i ↦ continuous_const.sub ((continuous_apply i).div_const 2)))))
    rw [mathcalTIntegral_def, calPIntegral_def, boxAvg_add
      (hΦ_cont.fun_mul (hVc.fun_mul (continuous_rhoCom_rel hρ_cont_t x)))
      (hΦ_cont.fun_mul (continuous_deriv_of_contDiff (contDiff_rhoCom_time hρt x) t))]
    exact boxAvg_congr fun _ ↦ by dsimp only; ring
  let G (j : Fin 3) (p : Vec3 × ℝ) := partialReal j (φ t) (fun i ↦ x i + p.1 i * p.2 / 2)
  let Ef (j : Fin 3) (p : Vec3 × ℝ) := E t (fun i ↦ x i + p.1 i * p.2 / 2) j
  have hgrad_cont (j : Fin 3) :=
    (continuous_partialReal_of_contDiff hφ j).comp (continuous_midpoint x)
  have hE_cont (j : Fin 3) := (hE j).comp (continuous_midpoint x)
  let kerG (s : Vec3) : ℂ := ((∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3, s j * G j (s, τ) : ℝ) : ℂ)
  let kerE (s : Vec3) : ℂ := ((∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3, s j * Ef j (s, τ) : ℝ) : ℂ)
  let Ψ := dressedRhoCom ℏ e L (A t) (ρ t) M x
  let cE : ℂ := (e : ℂ) / (2 * Complex.I * (ℏ : ℂ))
  have hker_cont (F : Fin 3 → Vec3 × ℝ → ℝ) (hF : ∀ j, Continuous (F j)) : Continuous
      (fun s ↦ ((∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3, s j * F j (s, τ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_intervalIntegral_of_continuous
      (continuous_fin3_sum fun j ↦ ((continuous_apply j).comp continuous_fst).fun_mul (hF j)))
  have hdressed_cont : Continuous Ψ := by
    rw [show Ψ = fun s ↦ wilsonLineFullPhase ℏ e L (A t) M x s * rhoCom (ρ t) x s from
      funext fun _ ↦ dressedRhoCom_def ..]
    exact hΦ_cont.mul (continuous_rhoCom_rel hρ_cont_t x)
  have hdA_sub (s : Vec3) : (∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3,
        s j * deriv (fun u ↦ A u (fun i ↦ x i + s i * τ / 2) j) t) =
      -(∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3, s j * G j (s, τ)) -
        (∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3, s j * Ef j (s, τ)) := by
    have hrew : (fun τ ↦ ∑ j : Fin 3, s j * deriv (fun u ↦ A u (fun i ↦ x i + s i * τ / 2) j) t) =
        fun τ ↦ -(∑ j : Fin 3, s j * G j (s, τ) + ∑ j : Fin 3, s j * Ef j (s, τ)) :=
      funext fun τ ↦ by
        simp_rw [fun j ↦ neg_eq_iff_eq_neg.1 (hMaxw (fun i ↦ x i + s i * τ / 2) j), G, Ef,
          ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hi (F : Fin 3 → Vec3 × ℝ → ℝ) (hF : ∀ j, Continuous (F j)) : IntervalIntegrable
        (fun τ : ℝ ↦ ∑ j : Fin 3, s j * F j (s, τ)) volume (-1) 1 :=
      (continuous_fin3_sum fun j ↦ continuous_const.mul
        ((hF j).comp (continuous_const.prodMk (continuous_id (X := ℝ))))).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_neg, intervalIntegral.integral_add
      (hi G hgrad_cont) (hi Ef hE_cont)]; ring
  have hcalP_eq : calPIntegral ℏ e L (A t) (V t) (ρ t) M x =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L, (-cE) * kerG s * Ψ s := by
    rw [calPIntegral_def]; refine boxAvg_congr fun s ↦ ?_; dsimp only [kerG, G, Ψ, cE]
    rw [← wilsonLine_scalarPotential_eq_sub hφ hV x s, dressedRhoCom_def]
    push_cast; field_simp [Complex.ofReal_ne_zero.2 hℏ]; ring_nf
  have hdiff_eq : deriv (fun u ↦ discreteWigner ℏ e L (A u) (ρ u) M x) t -
      mathcalTIntegral ℏ e L A V ρ M t x = (Fourier.boxVolume L : ℂ)⁻¹ *
        ∫ s in Fourier.centeredBox L, (-cE) * kerE s * dressedRhoCom ℏ e L (A t) (ρ t) M x s := by
    have hsub : deriv (fun u ↦ discreteWigner ℏ e L (A u) (ρ u) M x) t -
        mathcalTIntegral ℏ e L A V ρ M t x = cE * (Fourier.boxVolume L : ℂ)⁻¹ *
          (∫ s in Fourier.centeredBox L, ((∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3,
            s j * deriv (fun u ↦ A u (fun i ↦ x i + s i * τ / 2) j) t : ℝ) : ℂ) * Ψ s) -
          calPIntegral ℏ e L (A t) (V t) (ρ t) M x := by
      rw [hsplit, rhsTimeDerivIntegral_eq_sub hℏ e L hAt hρt M t x]; dsimp only [cE, Ψ]; ring
    have hc_p (F : Fin 3 → Vec3 × ℝ → ℝ) (hF : ∀ j, Continuous (F j)) :
        Continuous fun s ↦ (-cE) * ((∫ τ in (-1 : ℝ)..1,
          ∑ j : Fin 3, s j * F j (s, τ) : ℝ) : ℂ) * Ψ s :=
      (continuous_const.fun_mul (hker_cont F hF)).fun_mul hdressed_cont
    rw [hsub, mul_assoc cE, const_mul_boxAvg, show (∫ s in Fourier.centeredBox L, cE *
          (((∫ τ in (-1 : ℝ)..1, ∑ j : Fin 3, s j * deriv (fun u ↦ A u (fun i ↦ x i + s i *
            τ / 2) j) t : ℝ) : ℂ) * Ψ s)) = ∫ s in Fourier.centeredBox L, (-cE) * kerG s * Ψ s +
          (-cE) * kerE s * Ψ s from setIntegral_congr_fun (Fourier.measurableSet_centeredBox L)
        fun s _ ↦ by dsimp only [kerG, kerE]; rw [hdA_sub s]; push_cast; ring,
      integral_add (integrableOn_centeredBox_of_continuous (hc_p G hgrad_cont))
        (integrableOn_centeredBox_of_continuous (hc_p Ef hE_cont)), mul_add, hcalP_eq,
      add_sub_cancel_left]
  have hparse := hasSum_boxFourierCoeff_const_mul_wilson hℏ e hL hA_cont hρ_cont_t M x
    (-cE) (hker_cont Ef hE_cont)
  rw [← hdiff_eq] at hparse; refine hparse.congr_fun fun m ↦ ?_
  rw [show Fourier.boxFourierCoeff L kerE m = -∫ τ in (-1 : ℝ)..1, kernelDF ℏ L (E t) x m τ by
    have hgc : Continuous fun p : Vec3 × ℝ ↦ ∑ j : Fin 3, p.1 j * Ef j p :=
      continuous_fin3_sum fun j ↦ ((continuous_apply j).comp continuous_fst).fun_mul (hE_cont j)
    dsimp only [kerE]
    rw [boxFourierCoeff_intervalIntegral_eq hgc m, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [kernelDF_eq_neg_boxFourierCoeff hℏ, neg_neg] ]; dsimp only [cE]; ring

/-- Electric-field reduction `\eqref{tau}` (`main.tex:520–530`). -/
theorem mathcalT_eq_dt_sub_electricSum {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) {L : Vec3} (hL : ∀ i, 0 < L i)
    {A : ℝ → Vec3 → Vec3} (hAt : ∀ j, ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ A p.1 p.2 j)) (t : ℝ)
    {φ : ℝ → Vec3 → ℝ} (hφ : ContDiff ℝ 1 (φ t)) {E : ℝ → Vec3 → Vec3}
    (hE : ∀ j, Continuous fun y ↦ E t y j) {V : ℝ → Vec3 → ℝ} (hV : ∀ y, V t y = e * φ t y)
    (hMaxw : ∀ y i, -deriv (fun u ↦ A u y i) t = partialReal i (φ t) y + E t y i)
    {ρ : ℝ → Vec3 → Vec3 → ℂ}
    (hρt : ContDiff ℝ 1 (fun p : ℝ × (Vec3 × Vec3) ↦ ρ p.1 p.2.1 p.2.2)) (M : Mode3) (x : Vec3) :
    mathcalTIntegral ℏ e L A V ρ M t x =
      deriv (fun u ↦ discreteWigner ℏ e L (A u) (ρ u) M x) t -
        ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
          ∑' m : Mode3, (∫ τ in (-1 : ℝ)..1, kernelDF ℏ L (E t) x m τ) *
            discreteWigner ℏ e L (A t) (ρ t) (M - m) x := by
  have heq := (hasSum_mathcalT_electric hℏ e hL hAt t hφ hE hV hMaxw hρt M x).tsum_eq
  simp_rw [mul_assoc ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))), tsum_mul_left] at heq; rw [heq]; ring

end TimeDerivAndPotential

section EvolutionEquationAndProperties

/-- Gauge-invariant semi-discrete Wigner evolution equation `\eqref{IWE}` (`main.tex:549–588`). -/
def wignerEvolutionEqIWE (ℏ mass e : ℝ) (L : Vec3) (E B : Vec3 → Vec3)
    (fw : ℝ → Mode3 → Vec3 → ℂ) (M : Mode3) (t : ℝ) (x : Vec3) : Prop :=
  deriv (fun u ↦ fw u M x) t +
      ∑ l : Fin 3, ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ) * partialCoord l (fw t M) x =
    ∑' m : Mode3, (((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
        (∫ τ in (-1 : ℝ)..1, kernelDF ℏ L E x m τ) * fw t (M - m) x -
      ((e / (2 * mass) : ℝ) : ℂ) * ∑ l : Fin 3,
        (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF ℏ L B x m τ l) *
          partialCoord l (fw t (M - m)) x + ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
        (∑ l : Fin 3, (∫ τ in (-1 : ℝ)..1, kernelHF ℏ L B x m τ l) *
          ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ)) * fw t (M - m) x +
      ((e : ℂ) ^ 2 / (4 * (mass : ℂ) * Complex.I * (ℏ : ℂ))) * (∫ τ in (-1 : ℝ)..1,
        ∫ η in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelIF ℏ L B x m η τ) * fw t (M - m) x)

/-- Defining equivalence for `wignerEvolutionEqIWE`. -/
@[simp] theorem wignerEvolutionEqIWE_iff (ℏ mass e : ℝ) (L : Vec3) (E B : Vec3 → Vec3)
    (fw : ℝ → Mode3 → Vec3 → ℂ) (M : Mode3) (t : ℝ) (x : Vec3) :
    wignerEvolutionEqIWE ℏ mass e L E B fw M t x ↔ deriv (fun u ↦ fw u M x) t +
        ∑ l : Fin 3, ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ) * partialCoord l (fw t M) x =
      ∑' m : Mode3, (((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
          (∫ τ in (-1 : ℝ)..1, kernelDF ℏ L E x m τ) * fw t (M - m) x -
        ((e / (2 * mass) : ℝ) : ℂ) * ∑ l : Fin 3,
          (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF ℏ L B x m τ l) *
            partialCoord l (fw t (M - m)) x + ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
          (∑ l : Fin 3, (∫ τ in (-1 : ℝ)..1, kernelHF ℏ L B x m τ l) *
            ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ)) * fw t (M - m) x +
        ((e : ℂ) ^ 2 / (4 * (mass : ℂ) * Complex.I * (ℏ : ℂ))) *
          (∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
            ((τ / 2 : ℝ) : ℂ) * kernelIF ℏ L B x m η τ) * fw t (M - m) x) := by
  rw [wignerEvolutionEqIWE]

/-- Derivation of `\eqref{IWE}` (`\eqref{main}`, `main.tex:542–588`) from the center-of-mass
minimal-coupling von Neumann equation `\eqref{generic2}`. -/
theorem wignerEvolutionEqIWE_of_vonNeumannComEq {ℏ mass : ℝ} (hℏ : ℏ ≠ 0) (hm : mass ≠ 0) (e : ℝ)
    {L : Vec3} (hL : ∀ i, 0 < L i) {A : ℝ → Vec3 → Vec3}
    (hAt : ∀ j, ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ A p.1 p.2 j)) (t : ℝ)
    (hAt2 : ∀ j, ContDiff ℝ 2 fun y ↦ A t y j) {φ : ℝ → Vec3 → ℝ} (hφ : ContDiff ℝ 1 (φ t))
    {E : ℝ → Vec3 → Vec3} (hE : ∀ j, Continuous fun y ↦ E t y j) {V : ℝ → Vec3 → ℝ}
    (hV : ∀ y, V t y = e * φ t y)
    (hMaxw : ∀ y i, -deriv (fun u ↦ A u y i) t = partialReal i (φ t) y + E t y i)
    {ρ : ℝ → Vec3 → Vec3 → ℂ}
    (hρt : ContDiff ℝ 1 (fun p : ℝ × (Vec3 × Vec3) ↦ ρ p.1 p.2.1 p.2.2))
    (hρ2 : ContDiff ℝ 2 (Function.uncurry (ρ t))) (M : Mode3) (x : Vec3)
    (hsupp : ∀ᶠ y in 𝓝 x, ∀ s, s ∉ Fourier.centeredBox L → rhoCom (ρ t) y s = 0)
    (hvn : ∀ s ∈ Fourier.centeredBox L, vonNeumannComEq ℏ mass e A V ρ t x s) :
    wignerEvolutionEqIWE ℏ mass e L (E t) (curl3D (A t))
      (fun u ↦ discreteWigner ℏ e L (A u) (ρ u)) M t x := by
  rw [wignerEvolutionEqIWE_iff]
  have hDe_eq_T : kineticDriftIntegralDe ℏ mass e L (A t) (ρ t) M x =
      mathcalTIntegral ℏ e L A V ρ M t x := by
    rw [← kineticIntegral_eq_De hℏ hm e hL hAt2 hρ2 M x hsupp, mathcalTIntegral_def]
    exact congrArg ((Fourier.boxVolume L : ℂ)⁻¹ * ·) (setIntegral_congr_fun
      (Fourier.measurableSet_centeredBox L) fun s hs ↦ by
        rw [(vonNeumannComEq_iff ℏ mass e A V ρ t x s).1 (hvn s hs)])
  let drift : ℂ := ∑ l : Fin 3, ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ) *
    partialCoord l (discreteWigner ℏ e L (A t) (ρ t) M) x
  have htot := ((hasSum_mathcalT_electric hℏ e hL hAt t hφ hE hV hMaxw hρt M x).add
    (hasSum_kineticDriftRHS_of_kineticDriftIntegralDe hℏ mass e hL hAt2 (hρ2.of_le (by norm_num))
      M x)).add (hasSum_ite_eq (0 : Mode3) drift)
  rw [hDe_eq_T, sub_add_cancel] at htot; rw [← htot.tsum_eq]
  refine tsum_congr fun m ↦ ?_; by_cases hm0 : m = 0 <;> simp [hm0, drift] <;> ring

/-- Gauge invariance of the electric field `E = -∂_t A - ∇φ` under `A' = A + ∇χ`,
`φ' = φ - ∂_t χ`. -/
theorem electricField_gauge_invariant {A : ℝ → Vec3 → Vec3} {φ : ℝ → Vec3 → ℝ}
    {χ : ℝ → Vec3 → ℝ} (hχ : ContDiff ℝ 2 (fun p : ℝ × Vec3 ↦ χ p.1 p.2)) (t : ℝ) (y : Vec3)
    (i : Fin 3) (hAt : DifferentiableAt ℝ (fun u ↦ A u y i) t)
    (hφ : DifferentiableAt ℝ (φ t) y) :
    -deriv (fun u ↦ A u y i + partialReal i (χ u) y) t -
        partialReal i (fun z ↦ φ t z - deriv (fun u ↦ χ u z) t) y =
      -deriv (fun u ↦ A u y i) t - partialReal i (φ t) y := by
  let F : ℝ × Vec3 → ℝ := fun p ↦ χ p.1 p.2
  have hdF := (hχ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t, y)
  let e1 : (ℝ × Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i 1)
  let e2 : (ℝ × Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))
  have hd1 : HasDerivAt (fun u ↦ partialReal i (χ u) y)
      (fderiv ℝ (fderiv ℝ F) (t, y) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), Pi.single i (1 : ℝ))) t := by
    rw [show (fun u ↦ partialReal i (χ u) y) = fun u ↦ e1 (fderiv ℝ F (u, y)) from funext fun u ↦ by
      rw [partialReal_def]; exact congrArg (· (Pi.single i 1)) ((hχ.differentiable two_ne_zero
        (u, y)).hasFDerivAt.comp y ((hasFDerivAt_const u y).prodMk (hasFDerivAt_id y))).fderiv]
    exact (e1.hasFDerivAt.comp t (hdF.hasFDerivAt.comp t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)))).hasDerivAt.congr_deriv rfl
  have hd2 : HasFDerivAt (fun z ↦ deriv (fun u ↦ χ u z) t)
      (e2.comp ((fderiv ℝ (fderiv ℝ F) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))) y := by
    rw [show (fun z ↦ deriv (fun u ↦ χ u z) t) = fun z ↦ e2 (fderiv ℝ F (t, z)) from
      funext fun z ↦ by
        rw [(hasFDerivAt_fst_of_contDiff (hχ.of_le (by norm_num)) t z).hasDerivAt.deriv]; rfl]
    exact e2.hasFDerivAt.comp y
      (hdF.hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)))
  have hcomm : deriv (fun u ↦ partialReal i (χ u) y) t =
      partialReal i (fun z ↦ deriv (fun u ↦ χ u z) t) y := by
    rw [hd1.deriv, partialReal_def, hd2.fderiv]
    exact hχ.contDiffAt.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), Pi.single i 1)
  rw [deriv_fun_add hAt hd1.differentiableAt, partialReal_def,
    fderiv_fun_sub hφ hd2.differentiableAt, sub_apply, ← partialReal_def, ← partialReal_def,
    hcomm]; ring

/-- Gauge invariance of `kernelHF` under `A ↦ A + ∇χ`. -/
theorem kernelHF_curl3D_add_grad (ℏ : ℝ) (L : Vec3) {A : Vec3 → Vec3}
    (hA : ∀ i, Differentiable ℝ fun y ↦ A y i) {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (x : Vec3) (m : Mode3) (τ : ℝ) :
    kernelHF ℏ L (curl3D fun y i ↦ A y i + partialReal i χ y) x m τ =
      kernelHF ℏ L (curl3D A) x m τ := by
  rw [show curl3D (fun y i ↦ A y i + partialReal i χ y) = curl3D A from
    funext fun y ↦ curl3D_add_grad_eq_self hA hχ y]

/-- Gauge invariance of `kernelIF` under `A ↦ A + ∇χ`. -/
theorem kernelIF_curl3D_add_grad (ℏ : ℝ) (L : Vec3) {A : Vec3 → Vec3}
    (hA : ∀ i, Differentiable ℝ fun y ↦ A y i) {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (x : Vec3) (m : Mode3) (η τ : ℝ) :
    kernelIF ℏ L (curl3D fun y i ↦ A y i + partialReal i χ y) x m η τ =
      kernelIF ℏ L (curl3D A) x m η τ := by
  rw [show curl3D (fun y i ↦ A y i + partialReal i χ y) = curl3D A from
    funext fun y ↦ curl3D_add_grad_eq_self hA hχ y]

/-- Gauge invariance of `\eqref{IWE}` (`\label{PoE}`, `main.tex:591–593`). -/
theorem wignerEvolutionEqIWE_gauge_invariant {ℏ : ℝ} (hℏ : ℏ ≠ 0) (mass e : ℝ) (L : Vec3)
    {A : ℝ → Vec3 → Vec3} (hA : ∀ u i, Continuous fun y ↦ A u y i) (t : ℝ)
    (hAd : ∀ i, Differentiable ℝ fun y ↦ A t y i)
    (hAt : ∀ y i, DifferentiableAt ℝ (fun u ↦ A u y i) t) {φ : ℝ → Vec3 → ℝ}
    (hφ : Differentiable ℝ (φ t)) {χ : ℝ → Vec3 → ℝ}
    (hχ : ContDiff ℝ 2 (fun p : ℝ × Vec3 ↦ χ p.1 p.2)) (ρ : ℝ → Vec3 → Vec3 → ℂ)
    (M : Mode3) (x : Vec3) :
    let A' : ℝ → Vec3 → Vec3 := fun u y i ↦ A u y i + partialReal i (χ u) y
    let φ' : ℝ → Vec3 → ℝ := fun u y ↦ φ u y - deriv (fun v ↦ χ v y) u
    let E : Vec3 → Vec3 := fun y i ↦ -deriv (fun u ↦ A u y i) t - partialReal i (φ t) y
    let E' : Vec3 → Vec3 := fun y i ↦ -deriv (fun u ↦ A' u y i) t - partialReal i (φ' t) y
    let ρ' : ℝ → Vec3 → Vec3 → ℂ := fun u r₁ r₂ ↦
      Complex.exp (Complex.I * ((e * (χ u r₁ - χ u r₂) / ℏ : ℝ) : ℂ)) * ρ u r₁ r₂
    wignerEvolutionEqIWE ℏ mass e L E' (curl3D (A' t))
        (fun u ↦ discreteWigner ℏ e L (A' u) (ρ' u)) M t x ↔
      wignerEvolutionEqIWE ℏ mass e L E (curl3D (A t))
        (fun u ↦ discreteWigner ℏ e L (A u) (ρ u)) M t x := by
  intro A' φ' E E' ρ'
  have hχu (u : ℝ) : ContDiff ℝ 1 (χ u) :=
    (hχ.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hfw : (fun u ↦ discreteWigner ℏ e L (A' u) (ρ' u)) =
      fun u ↦ discreteWigner ℏ e L (A u) (ρ u) := by
    ext u m y; simpa [A', ρ', partialReal_def] using
      discreteWigner_gauge_invariant hℏ e L (hχu u) (hA u) (ρ u) m y
  rw [show E' = E from funext fun y ↦ funext fun i ↦ electricField_gauge_invariant hχ t y i
      (hAt y i) (hφ y), show curl3D (A' t) = curl3D (A t) from funext fun y ↦
      curl3D_add_grad_eq_self hAd (hχ.comp (contDiff_const.prodMk contDiff_id)) y, hfw]

@[simp] theorem curl3D_zero : curl3D (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by
  ext y k; fin_cases k <;> simp [curl3D_apply, partialReal_def]

@[simp] theorem kernelHF_zero_magnetic (ℏ : ℝ) (L : Vec3) (x : Vec3) (m : Mode3) (τ : ℝ) :
    kernelHF ℏ L (fun _ _ ↦ 0) x m τ = 0 := by
  ext j; fin_cases j <;> simp [kernelHF_apply, cross_apply]

@[simp] theorem kernelIF_zero_magnetic (ℏ : ℝ) (L : Vec3) (x : Vec3) (m : Mode3) (η τ : ℝ) :
    kernelIF ℏ L (fun _ _ ↦ 0) x m η τ = 0 := by simp [kernelIF_def, cross_apply]

/-- Electrostatic (`B = 0`) specialization of `\eqref{IWE}`. -/
theorem wignerEvolutionEqIWE_electrostatic (ℏ mass e : ℝ) (L : Vec3) (E : Vec3 → Vec3)
    (fw : ℝ → Mode3 → Vec3 → ℂ) (M : Mode3) (t : ℝ) (x : Vec3) :
    wignerEvolutionEqIWE ℏ mass e L E (fun _ _ ↦ 0) fw M t x ↔ deriv (fun u ↦ fw u M x) t +
          ∑ l : Fin 3, ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ) * partialCoord l (fw t M) x =
        ∑' m : Mode3, ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
          (∫ τ in (-1 : ℝ)..1, kernelDF ℏ L E x m τ) * fw t (M - m) x := by
  simp [wignerEvolutionEqIWE_iff]

/-- Closed-form evaluation of `kernelDF` for a spatially uniform electric field `E₀`. -/
theorem kernelDF_const_electric {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec3} (hL : ∀ i, 0 < L i)
    (E₀ x : Vec3) (m : Mode3) (τ : ℝ) :
    kernelDF ℏ L (fun _ ↦ E₀) x m τ =
      -∑ i : Fin 3, (E₀ i : ℂ) *
        (if (∀ j, j ≠ i → m j = 0) ∧ m i ≠ 0 then
          Complex.I * (-1 : ℂ) ^ (m i) * (L i : ℂ) / (2 * Real.pi * (m i : ℂ)) else 0) := by
  rw [kernelDF_eq_neg_boxFourierCoeff hℏ]; congr 1
  have hint (i : Fin 3) : IntegrableOn (fun s : Vec3 ↦ ((s i * E₀ i : ℝ) : ℂ))
      (Fourier.centeredBox L) := integrableOn_centeredBox_of_continuous
    (Complex.continuous_ofReal.comp ((continuous_apply i).mul_const _))
  rw [show (fun s : Vec3 ↦ ((∑ i : Fin 3, s i * E₀ i : ℝ) : ℂ)) = fun s : Vec3 ↦
      ∑ i : Fin 3, ((s i * E₀ i : ℝ) : ℂ) from by ext s; simp [Complex.ofReal_sum],
    boxFourierCoeff_fin3_sum L _ hint m]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun s : Vec3 ↦ ((s i * E₀ i : ℝ) : ℂ)) = fun s ↦ (E₀ i : ℂ) • (s i : ℂ) from
      funext fun s ↦ by push_cast; rw [smul_eq_mul, mul_comm],
    Fourier.boxFourierCoeff_smul, smul_eq_mul, Fourier.boxFourierCoeff_coord_apply hL i
      (fun r : ℝ ↦ (r : ℂ)) m, show (L i : ℂ)⁻¹ * ∫ t in (-(L i / 2))..(L i / 2), Complex.exp
        (-Complex.I * (Fourier.boxWaveVector L m i * t : ℝ)) * (t : ℂ) =
      Fourier.boxMoment (L i) 1 (m i) from by rw [Fourier.boxWaveVector_apply]; simpa only
        [pow_one] using Fourier.boxMoment_eq_waveVector_integral (L i) 1 (m i),
    Fourier.boxMoment_one (hL i) (m i)]; by_cases hm : m i = 0 <;> simp [hm]

/-- Alternating harmonic mode formula `\eqref{harmonic}` (`main.tex:597–603`) for a uniform
electric field `E₀` along coordinate axis `i` at mode `m = Function.update 0 i k` (`k ≠ 0`). -/
theorem kernelDF_const_electric_axis {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec3} (hL : ∀ j, 0 < L j)
    (E₀ x : Vec3) (i : Fin 3) {k : ℤ} (hk : k ≠ 0) (τ : ℝ) :
    kernelDF ℏ L (fun _ ↦ E₀) x (Function.update 0 i k) τ =
      -Complex.I * (ℏ : ℂ) * (E₀ i : ℂ) *
        ((-1 : ℂ) ^ k / ((k : ℂ) * (discreteMomentumStep ℏ L i : ℂ))) := by
  rw [kernelDF_const_electric hℏ hL E₀ x _ τ, Finset.sum_eq_single i (fun j _ hj ↦ by
      have hnc : ¬((∀ r, r ≠ j → Function.update (0 : Mode3) i k r = 0) ∧
          Function.update (0 : Mode3) i k j ≠ 0) :=
        fun ⟨h, _⟩ ↦ hk (by simpa [Function.update_self] using h i hj.symm)
      simp [hnc]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  have hc : (∀ r, r ≠ i → Function.update (0 : Mode3) i k r = 0) ∧
      Function.update (0 : Mode3) i k i ≠ 0 :=
    ⟨fun r hr ↦ by simp [Function.update_of_ne hr], by simpa using hk⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; simp only [Function.update_self,
    discreteMomentumStep_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.2 hℏ, Int.cast_ne_zero.2 hk,
    Complex.ofReal_ne_zero.2 Real.pi_ne_zero, Complex.ofReal_ne_zero.2 (hL i).ne']

/-- Non-absolute summability of the alternating harmonic electric kernel series
`\eqref{harmonic}` (`main.tex:605–606`) along axis `i` when `E₀ i ≠ 0`. -/
theorem not_summable_norm_harmonic_axis {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec3} (hL : ∀ j, 0 < L j)
    {E₀ : Vec3} {i : Fin 3} (hEi : E₀ i ≠ 0) (x : Vec3) :
    ¬Summable fun k : ℤ ↦
      ‖∫ τ in (-1 : ℝ)..1, kernelDF ℏ L (fun _ ↦ E₀) x (Function.update 0 i k) τ‖ := by
  intro hsum
  have hnat := hsum.comp_injective (i := fun n : ℕ ↦ (n : ℤ) + 1)
    fun _ _ h ↦ Int.ofNat.inj (add_right_cancel h)
  let c : ℝ := 2 * |ℏ| * |E₀ i| / |discreteMomentumStep ℏ L i|
  have hdm : discreteMomentumStep ℏ L i ≠ 0 := by
    rw [discreteMomentumStep_def]; exact div_ne_zero (mul_ne_zero (by positivity) hℏ) (hL i).ne'
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos (by norm_num) (abs_pos.2 hℏ))
    (abs_pos.2 hEi)) (abs_pos.2 hdm)
  have hnorm (n : ℕ) : ‖∫ τ in (-1 : ℝ)..1, kernelDF ℏ L (fun _ ↦ E₀) x
      (Function.update 0 i ((n : ℤ) + 1)) τ‖ = c * (1 / ((n : ℝ) + 1)) := by
    have hk : ((n : ℤ) + 1) ≠ 0 := by omega
    simp_rw [kernelDF_const_electric_axis hℏ hL E₀ x i hk, intervalIntegral.integral_const,
      sub_neg_eq_add, one_add_one_eq_two, Complex.real_smul]
    have hn_norm : ‖(((n : ℤ) + 1 : ℤ) : ℂ)‖ = (n : ℝ) + 1 := by
      rw [show (((n : ℤ) + 1 : ℤ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) from by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]; push_cast; rfl
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_zpow, norm_one, one_zpow, hn_norm,
      Real.norm_eq_abs, one_div]
    simp only [c]; field_simp [(abs_pos.2 hdm).ne', show (n : ℝ) + 1 ≠ 0 by positivity]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by
    simpa [Function.comp_apply, hnorm, inv_mul_cancel_left₀ hc_pos.ne'] using hnat.mul_left c⁻¹))

/-- Divergence of `kernelDF` at a fixed nonzero mode `k` in the large-box limit `L i → ∞`
(`main.tex:595–603`). -/
theorem tendsto_norm_kernelDF_const_electric_atTop {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L₀ : Vec3}
    (hL₀ : ∀ j, 0 < L₀ j) {E₀ : Vec3} {i : Fin 3} (hEi : E₀ i ≠ 0) (x : Vec3) {k : ℤ}
    (hk : k ≠ 0) (τ : ℝ) :
    Tendsto (fun l : ℝ ↦ ‖kernelDF ℏ (Function.update L₀ i l) (fun _ ↦ E₀) x
      (Function.update 0 i k) τ‖) atTop atTop := by
  let c : ℝ := |E₀ i| / (2 * Real.pi * |(k : ℝ)|)
  have hc_pos : 0 < c := div_pos (abs_pos.2 hEi)
    (mul_pos (by positivity) (abs_pos.2 (Int.cast_ne_zero.2 hk)))
  have hev : ∀ᶠ l in atTop,
      ‖kernelDF ℏ (Function.update L₀ i l) (fun _ ↦ E₀) x (Function.update 0 i k) τ‖ = c * l :=
    (eventually_gt_atTop (0 : ℝ)).mono fun l hl ↦ by
      have hL : ∀ j, 0 < Function.update L₀ i l j := fun j ↦ by
        by_cases hj : j = i <;> simp [hj, hl, hL₀]
      have hk_norm : ‖(k : ℂ)‖ = |(k : ℝ)| := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      rw [kernelDF_const_electric_axis hℏ hL E₀ x i hk τ, discreteMomentumStep_def,
        Function.update_self]
      simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        norm_zpow, norm_one, one_zpow, hk_norm, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hl]
      simp only [c]; field_simp [(abs_pos.2 hℏ).ne']
  exact (tendsto_id.const_mul_atTop hc_pos).congr' (hev.mono fun _ h ↦ h.symm)

/-- Vanishing of the second curly-bracket kernel integral in `\eqref{IWE}` for any homogeneous
magnetic field `B(x) = B₀` (`main.tex:611`). -/
theorem integral_tau_kernelHF_const_magnetic_eq_zero (ℏ : ℝ) (L : Vec3) (B₀ x : Vec3)
    (m : Mode3) (l : Fin 3) :
    (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF ℏ L (fun _ ↦ B₀) x m τ l) = 0 := by
  simp_rw [show ∀ τ : ℝ, kernelHF ℏ L (fun _ ↦ B₀) x m τ l = kernelHF ℏ L (fun _ ↦ B₀) x m 0 l
    from fun _ ↦ by rw [kernelHF_apply, kernelHF_apply], intervalIntegral.integral_mul_const,
    integral_tau_half, zero_mul]

/-- Vanishing of the fourth curly-bracket double kernel integral in `\eqref{IWE}` for any
homogeneous magnetic field `B(x) = B₀` (`main.tex:611`). -/
theorem integral_tau_eta_kernelIF_const_magnetic_eq_zero (ℏ : ℝ) (L : Vec3) (B₀ x : Vec3)
    (m : Mode3) : (∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
      ((τ / 2 : ℝ) : ℂ) * kernelIF ℏ L (fun _ ↦ B₀) x m η τ) = 0 := by
  simp_rw [show ∀ τ η : ℝ, kernelIF ℏ L (fun _ ↦ B₀) x m η τ = kernelIF ℏ L (fun _ ↦ B₀) x m 0 0
      from fun _ _ ↦ by rw [kernelIF_def, kernelIF_def], intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_tau_half,
    zero_mul]

/-- In a homogeneous magnetic field `B(x) = B₀`, both the second (`H^F`-gradient) and fourth
(`I^F`) terms of `\eqref{IWE}` vanish identically (`main.tex:611`). -/
theorem wignerEvolutionEqIWE_homogeneous_magnetic_iff (ℏ mass e : ℝ) (L : Vec3)
    (E : Vec3 → Vec3) (B₀ : Vec3) (fw : ℝ → Mode3 → Vec3 → ℂ) (M : Mode3) (t : ℝ) (x : Vec3) :
    wignerEvolutionEqIWE ℏ mass e L E (fun _ ↦ B₀) fw M t x ↔ deriv (fun u ↦ fw u M x) t +
        ∑ l : Fin 3, ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ) * partialCoord l (fw t M) x =
      ∑' m : Mode3, (((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
          (∫ τ in (-1 : ℝ)..1, kernelDF ℏ L E x m τ) * fw t (M - m) x +
        ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * (∑ l : Fin 3, (∫ τ in (-1 : ℝ)..1,
          kernelHF ℏ L (fun _ ↦ B₀) x m τ l) * ((discreteMomentum ℏ L M l / mass : ℝ) : ℂ)) *
            fw t (M - m) x) := by
  simp_rw [wignerEvolutionEqIWE_iff, integral_tau_kernelHF_const_magnetic_eq_zero,
    integral_tau_eta_kernelIF_const_magnetic_eq_zero]; simp

private lemma contDiff_partialCoord_fst {n : ℕ} {F : Vec3 × Vec3 → ℂ} (hF : ContDiff ℝ (n + 1) F)
    (l : Fin 3) : ContDiff ℝ n (fun p : Vec3 × Vec3 ↦ partialCoord l (fun z ↦ F (z, p.2)) p.1) := by
  rw [show (fun p : Vec3 × Vec3 ↦ partialCoord l (fun z ↦ F (z, p.2)) p.1) = fun p ↦
      ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ), (0 : Vec3)) (fderiv ℝ F p) from
    funext fun p ↦ by
      have hfd : HasFDerivAt (fun z ↦ F (z, p.2)) ((fderiv ℝ F p).comp
          (ContinuousLinearMap.inl ℝ Vec3 Vec3)) p.1 := (hF.differentiable (by simp)
        p).hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
      rw [partialCoord_def, hfd.fderiv]; rfl]
  exact (ContinuousLinearMap.apply ℝ ℂ _).contDiff.comp (hF.fderiv_right le_rfl)

private lemma contDiff_partialCoord_snd {n : ℕ} {F : Vec3 × Vec3 → ℂ} (hF : ContDiff ℝ (n + 1) F)
    (l : Fin 3) : ContDiff ℝ n (fun p : Vec3 × Vec3 ↦ partialCoord l (fun z ↦ F (p.1, z)) p.2) := by
  rw [show (fun p : Vec3 × Vec3 ↦ partialCoord l (fun z ↦ F (p.1, z)) p.2) = fun p ↦
      ContinuousLinearMap.apply ℝ ℂ ((0 : Vec3), Pi.single l (1 : ℝ)) (fderiv ℝ F p) from
    funext fun p ↦ by
      have hfd : HasFDerivAt (fun z ↦ F (p.1, z)) ((fderiv ℝ F p).comp
          (ContinuousLinearMap.inr ℝ Vec3 Vec3)) p.2 := (hF.differentiable (by simp)
        p).hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
      rw [partialCoord_def, hfd.fderiv]; rfl]
  exact (ContinuousLinearMap.apply ℝ ℂ _).contDiff.comp (hF.fderiv_right le_rfl)

/-- Intended-domain non-vacuity witness for `\eqref{IWE}`: an explicit smooth compactly supported
Hermitian pure-state density matrix family `ρ` in a linear magnetic field `B = curl3D A` and
uniform electric field `E = (1, 0, 0)` on `L = (4, 4, 4)` satisfying `wignerEvolutionEqIWE` for
every mode `M`, with strictly positive zero-mode Wigner density and simultaneously nonzero electric
(`D^F`) and inhomogeneous-magnetic (`∫ (τ/2) H^F`) kernels. -/
theorem exists_nontrivial_wignerEvolutionEqIWE_witness :
    let L : Vec3 := fun _ ↦ 4
    let x₀ : Vec3 := fun _ ↦ 1
    let A : ℝ → Vec3 → Vec3 := fun _ y ↦ ![0, (1 / 4) * y 0 ^ 2, 0]
    let E : ℝ → Vec3 → Vec3 := fun _ _ ↦ ![1, 0, 0]
    let B : ℝ → Vec3 → Vec3 := fun u ↦ curl3D (A u)
    ∃ ρ : ℝ → Vec3 → Vec3 → ℂ,
      ContDiff ℝ 1 (fun p : ℝ × (Vec3 × Vec3) ↦ ρ p.1 p.2.1 p.2.2) ∧
      (∀ r₁ r₂, ρ 0 r₂ r₁ = star (ρ 0 r₁ r₂)) ∧
      (∀ M, wignerEvolutionEqIWE 1 1 1 L (E 0) (B 0)
        (fun u ↦ discreteWigner 1 1 L (A u) (ρ u)) M 0 x₀) ∧
      0 < (discreteWigner 1 1 L (A 0) (ρ 0) 0 x₀).re ∧
      (∫ τ in (-1 : ℝ)..1, kernelDF 1 L (E 0) x₀ (Function.update 0 0 1) τ) ≠ 0 ∧
      (∫ τ in (-1 : ℝ)..1, ((τ / 2 : ℝ) : ℂ) * kernelHF 1 L (B 0) x₀ 0 τ 1) ≠ 0 := by
  intro L x₀ A E B
  let V : ℝ → Vec3 → ℝ := fun _ y ↦ -y 0
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ψ : Vec3 → ℂ := fun r ↦ ∏ i : Fin 3, (b (r i - x₀ i) : ℂ)
  let ρ₀ : Vec3 → Vec3 → ℂ := fun r₁ r₂ ↦ ψ r₁ * star (ψ r₂)
  let ρ : ℝ → Vec3 → Vec3 → ℂ := fun t r₁ r₂ ↦ ρ₀ r₁ r₂ + (t : ℂ) *
    (twoPointKineticCommutator 1 1 1 (A 0) ρ₀ r₁ r₂ +
      (Complex.I * (1 : ℂ))⁻¹ * ((V 0 r₁ - V 0 r₂ : ℝ) : ℂ) * ρ₀ r₁ r₂)
  have hL : ∀ i, 0 < L i := fun _ ↦ by norm_num [L]
  have hA_cd (n : ℕ) : ∀ j, ContDiff ℝ n (fun y : Vec3 ↦ A 0 y j) := fun j ↦ by
    fin_cases j <;> simp only [A] <;>
      first | exact contDiff_const | exact contDiff_const.mul ((contDiff_apply ℝ _ 0).pow 2)
  have hAt : ∀ j, ContDiff ℝ 1 (fun p : ℝ × Vec3 ↦ A p.1 p.2 j) :=
    fun j ↦ (hA_cd 1 j).comp contDiff_snd
  have hψ3 : ContDiff ℝ 3 ψ := by
    have hc (i : Fin 3) : ContDiff ℝ 3 (fun r : Vec3 ↦ (b (r i - x₀ i) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((b.contDiff (n := (3 : ℕ∞))).comp ((contDiff_apply ℝ _ i).sub contDiff_const))
    simp only [ψ, Fin.prod_univ_three]; exact ((hc 0).mul (hc 1)).mul (hc 2)
  have hρ₀3 : ContDiff ℝ 3 (Function.uncurry ρ₀) := (hψ3.comp contDiff_fst).mul
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hψ3.comp contDiff_snd))
  have hcomm_cd : ContDiff ℝ 1 (Function.uncurry (twoPointKineticCommutator 1 1 1 (A 0) ρ₀)) := by
    have hA1 (l : Fin 3) := Complex.ofRealCLM.contDiff.comp
      ((contDiff_const (c := (1 : ℝ))).mul ((hA_cd 2 l).comp (contDiff_fst (F := Vec3))))
    have hA2 (l : Fin 3) := Complex.ofRealCLM.contDiff.comp
      ((contDiff_const (c := (1 : ℝ))).mul ((hA_cd 2 l).comp (contDiff_snd (E := Vec3))))
    have hF1 (l : Fin 3) := ((contDiff_const (c := -Complex.I * (1 : ℂ))).mul
      (contDiff_partialCoord_fst (n := 2) hρ₀3 l)).sub ((hA1 l).mul (hρ₀3.of_le (by norm_num)))
    have hF2 (l : Fin 3) := ((contDiff_const (c := Complex.I * (1 : ℂ))).mul
      (contDiff_partialCoord_snd (n := 2) hρ₀3 l)).sub ((hA2 l).mul (hρ₀3.of_le (by norm_num)))
    change ContDiff ℝ 1 fun p : Vec3 × Vec3 ↦ twoPointKineticCommutator 1 1 1 (A 0) ρ₀ p.1 p.2
    simp_rw [twoPointKineticCommutator_def]
    exact (contDiff_const (c := (2 * (1 : ℂ) * Complex.I * 1)⁻¹)).mul (ContDiff.sum fun l _ ↦
      (((contDiff_const (c := -Complex.I * 1)).mul (contDiff_partialCoord_fst (n := 1)
          (hF1 l) l)).sub (((hA1 l).of_le (by norm_num)).mul ((hF1 l).of_le (by norm_num)))).sub
        (((contDiff_const (c := Complex.I * 1)).mul (contDiff_partialCoord_snd (n := 1)
          (hF2 l) l)).sub (((hA2 l).of_le (by norm_num)).mul ((hF2 l).of_le (by norm_num)))))
  have hV_cd : ContDiff ℝ 1 (fun p : Vec3 × Vec3 ↦ ((V 0 p.1 - V 0 p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_apply ℝ _ 0).comp contDiff_fst).neg.sub
      ((contDiff_apply ℝ _ 0).comp contDiff_snd).neg)
  have hρt : ContDiff ℝ 1 (fun p : ℝ × (Vec3 × Vec3) ↦ ρ p.1 p.2.1 p.2.2) :=
    ((hρ₀3.of_le (by norm_num)).comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp
      contDiff_fst).mul ((hcomm_cd.comp contDiff_snd).add ((contDiff_const.mul
      (hV_cd.comp contDiff_snd)).mul ((hρ₀3.of_le (by norm_num)).comp contDiff_snd))))
  have hρ0_eq : ρ 0 = ρ₀ := by ext r₁ r₂; simp [ρ]
  have hherm : ∀ r₁ r₂, ρ 0 r₂ r₁ = star (ρ 0 r₁ r₂) :=
    fun _ _ ↦ by rw [hρ0_eq]; dsimp only [ρ₀]; rw [star_mul, star_star]
  have hMaxw : ∀ y i, -deriv (fun u ↦ A u y i) 0 = partialReal i (V 0) y + E 0 y i := fun y i ↦ by
    have hfd : HasFDerivAt (V 0)
        (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) y :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt (x := y)).neg
    rw [deriv_const, neg_zero, partialReal_def, hfd.fderiv]; fin_cases i <;> simp [E]
  have hsupp : ∀ᶠ y in 𝓝 x₀, ∀ s, s ∉ Fourier.centeredBox L → rhoCom (ρ 0) y s = 0 := by
    refine eventually_of_mem (Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 2))
      fun y hy s hs ↦ ?_
    rw [hρ0_eq, rhoCom_def]; simp only [Fourier.mem_centeredBox, Set.mem_Ioo, not_forall,
      not_and_or, not_lt, L] at hs; obtain ⟨i, hi⟩ := hs
    have hyi : |y i - x₀ i| < 1 / 2 := (norm_le_pi_norm (y - x₀) i).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have hnot : (y i + s i / 2) - x₀ i ∉ Function.support b := by
      have htri := abs_sub_abs_le_abs_sub (s i / 2) (-(y i - x₀ i))
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        show s i / 2 - -(y i - x₀ i) = y i + s i / 2 - x₀ i by ring] at htri
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]; dsimp only [b]
      rcases hi with h | h <;> linarith [neg_le_abs (s i), le_abs_self (s i)]
    dsimp [ρ₀, ψ]; rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Function.notMem_support.1 hnot]), zero_mul]
  have hvn : ∀ s ∈ Fourier.centeredBox L, vonNeumannComEq 1 1 1 A V ρ 0 x₀ s := fun s _ ↦ by
    rw [vonNeumannComEq_iff, hρ0_eq, minimalCouplingKineticLHS_eq_twoPoint_commutator 1 1 1
      (hA_cd 1) (hρ₀3.of_le (by norm_num)) x₀ s]
    let K : ℂ := twoPointKineticCommutator 1 1 1 (A 0) ρ₀
        (fun i ↦ x₀ i + s i / 2) (fun i ↦ x₀ i - s i / 2) + (Complex.I * (1 : ℂ))⁻¹ *
      ((V 0 (fun i ↦ x₀ i + s i / 2) - V 0 (fun i ↦ x₀ i - s i / 2) : ℝ) : ℂ) * rhoCom ρ₀ x₀ s
    have hder : HasDerivAt (fun u : ℝ ↦ rhoCom (ρ u) x₀ s) K 0 := by
      rw [show (fun u : ℝ ↦ rhoCom (ρ u) x₀ s) = fun u : ℝ ↦ rhoCom ρ₀ x₀ s + (u : ℂ) * K from
        funext fun _ ↦ by simp [rhoCom_def, ρ, K] ]
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const K).const_add (rhoCom ρ₀ x₀ s)
    rw [hder.deriv]; simp only [K, Complex.ofReal_one, mul_one]; ring
  have hIWE := fun M ↦ wignerEvolutionEqIWE_of_vonNeumannComEq one_ne_zero one_ne_zero 1 hL hAt 0
    (hA_cd 2) ((contDiff_apply ℝ _ 0).neg) (fun _ ↦ continuous_const) (fun _ ↦ (one_mul _).symm)
    hMaxw hρt (hρ0_eq ▸ hρ₀3.of_le (by norm_num)) M x₀ hsupp hvn
  refine ⟨ρ, hρt, hherm, hIWE, ?_, ?_, ?_⟩
  · let p (s : Vec3) : ℝ := ∏ i : Fin 3, b (s i / 2) ^ 2
    have hρ_eq (s : Vec3) :
        ρ 0 (fun i ↦ x₀ i + s i / 2) (fun i ↦ x₀ i - s i / 2) = ((p s : ℝ) : ℂ) := by
      rw [hρ0_eq]; dsimp only [ρ₀, ψ, p]
      rw [← Complex.ofReal_prod, Complex.star_def, ← Complex.ofReal_prod, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
      refine congrArg Complex.ofReal (Finset.prod_congr rfl fun i _ ↦ ?_)
      have hev : b (-(s i / 2)) = b (s i / 2) := by simpa using b.neg (s i / 2)
      rw [add_sub_cancel_left, sub_sub_cancel_left]; simpa [sq] using congrArg (b (s i / 2) * ·) hev
    have hp_cont : Continuous p := by
      have hc (i : Fin 3) : Continuous (fun s : Vec3 ↦ b (s i / 2) ^ 2) :=
        (b.continuous.comp ((continuous_apply i).div_const 2)).pow 2
      simp only [p, Fin.prod_univ_three]; exact ((hc 0).mul (hc 1)).mul (hc 2)
    have hW_cont : Continuous fun s ↦ wilsonLineIntegral (A 0) x₀ s := by
      simp_rw [wilsonLineIntegral_def]; exact continuous_const.mul (continuous_fin3_sum fun j ↦
        (continuous_apply j).fun_mul (continuous_intervalIntegral_of_continuous
          (((hA_cd 1 j).continuous).comp (continuous_midpoint x₀))))
    have hint_w : IntegrableOn (fun s : Vec3 ↦ wilsonLinePhase 1 1 (A 0) x₀ s * ((p s : ℝ) : ℂ))
        (Fourier.centeredBox L) := integrableOn_centeredBox_of_continuous
      ((continuous_wilsonLinePhase_rel (ℏ := 1) 1 (fun j ↦ (hA_cd 1 j).continuous) x₀).fun_mul
        (Complex.continuous_ofReal.comp hp_cont))
    have hre : (discreteWigner 1 1 L (A 0) (ρ 0) 0 x₀).re = (Fourier.boxVolume L)⁻¹ *
        ∫ s in Fourier.centeredBox L, Real.cos (wilsonLineIntegral (A 0) x₀ s) * p s := by
      rw [discreteWigner_def]; simp only [discreteMomentum_zero, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, one_mul]
      rw [setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦
          congrArg _ (hρ_eq s), ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hint_w]
      refine congrArg _ (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_)
      rw [Complex.reCLM_apply, wilsonLinePhase_eq_cexp_wilsonLineIntegral, show -Complex.I *
          ((1 / 1 : ℝ) : ℂ) * (wilsonLineIntegral (A 0) x₀ s : ℂ) =
          ((-wilsonLineIntegral (A 0) x₀ s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Real.cos_neg]
    have hcos_lb {s : Vec3} (hs : ∀ i, |s i| < 1) :
        Real.cos (9 / 16) ≤ Real.cos (wilsonLineIntegral (A 0) x₀ s) := by
      have hθ : |wilsonLineIntegral (A 0) x₀ s| ≤ 9 / 16 := by
        rw [wilsonLineIntegral_def, Fin.sum_univ_three, show (1 / 2 : ℝ) * _ =
            (1 / 2 : ℝ) * (s 1 * ∫ τ in (-1 : ℝ)..1, (1 / 4 : ℝ) * (1 + s 0 * τ / 2) ^ 2) by
          simp [A, x₀], abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul]
        have hnorm : ‖∫ τ in (-1 : ℝ)..1, (1 / 4 : ℝ) * (1 + s 0 * τ / 2) ^ 2‖ ≤
            (9 / 16 : ℝ) * |1 - (-1 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
            rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
            have h1 : |1 + s 0 * τ / 2| ≤ 3 / 2 := (abs_add_le (1 : ℝ) _).trans <| by
              rw [abs_one, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              nlinarith [(hs 0).le, abs_nonneg (s 0), abs_le.2 ⟨hτ.1.le, hτ.2⟩]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_pow]
            nlinarith [pow_le_pow_left₀ (abs_nonneg _) h1 2]
        rw [Real.norm_eq_abs, show |1 - (-1 : ℝ)| = 2 by norm_num] at hnorm
        nlinarith [(hs 1).le, abs_nonneg (s 1),
          abs_nonneg (∫ τ in (-1 : ℝ)..1, (1 / 4 : ℝ) * (1 + s 0 * τ / 2) ^ 2)]
      rw [← Real.cos_abs (wilsonLineIntegral (A 0) x₀ s)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) hθ
    have hcos_pos : 0 < Real.cos (9 / 16) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    let S₀ := Fourier.centeredBox (fun _ : Fin 3 ↦ (1 / 4 : ℝ))
    have hS0_pos : 0 < ∫ _ in S₀, Real.cos (9 / 16) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Fourier.volume_centeredBox_toReal
        fun _ ↦ by norm_num]; exact mul_pos (Fourier.boxVolume_pos fun _ ↦ by norm_num) hcos_pos
    have hint_cp := integrableOn_centeredBox_of_continuous (L := L)
      ((Real.continuous_cos.comp hW_cont).mul hp_cont)
    have hmono1 : (∫ _ in S₀, Real.cos (9 / 16)) ≤
        ∫ s in S₀, Real.cos (wilsonLineIntegral (A 0) x₀ s) * p s := by
      refine setIntegral_mono_on (integrableOn_const (hs := volume_centeredBox_ne_top _))
        (hint_cp.mono_set (Fourier.centeredBox_mono fun _ ↦ by norm_num [L]))
        (Fourier.measurableSet_centeredBox _) fun s hs ↦ ?_
      have hi (i : Fin 3) := Fourier.mem_centeredBox.1 hs i
      have hp1 : p s = 1 := Finset.prod_eq_one fun i _ ↦ by
        have hm : s i / 2 ∈ Metric.closedBall (0 : ℝ) b.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
          dsimp only [b]; exact ⟨by linarith [(hi i).1], by linarith [(hi i).2]⟩
        rw [b.one_of_mem_closedBall hm, one_pow]
      rw [hp1, mul_one]
      exact hcos_lb fun i ↦ abs_lt.2 ⟨by linarith [(hi i).1], by linarith [(hi i).2]⟩
    have hmono2 : (∫ s in S₀, Real.cos (wilsonLineIntegral (A 0) x₀ s) * p s) ≤
        ∫ s in Fourier.centeredBox L, Real.cos (wilsonLineIntegral (A 0) x₀ s) * p s :=
      setIntegral_mono_set hint_cp (Eventually.of_forall fun s ↦ by
        by_cases hs : ∀ i, |s i| < 1
        · exact mul_nonneg (hcos_pos.le.trans (hcos_lb hs))
            (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        · push Not at hs; obtain ⟨i, hi⟩ := hs
          have hnot : s i / 2 ∉ Function.support b := by
            rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          dsimp only [p]; rw [Finset.prod_eq_zero (Finset.mem_univ i)
            (by rw [Function.notMem_support.1 hnot, zero_pow two_ne_zero]), mul_zero]; exact le_rfl)
        (Eventually.of_forall (Fourier.centeredBox_mono fun _ ↦ by norm_num [L]))
    rw [hre]; exact mul_pos (inv_pos.2 (Fourier.boxVolume_pos hL))
      (lt_of_lt_of_le hS0_pos (hmono1.trans hmono2))
  · rw [show (E 0 : Vec3 → Vec3) = fun _ ↦ ![1, 0, 0] from rfl]
    simp_rw [kernelDF_const_electric_axis one_ne_zero hL _ x₀ 0 (by norm_num : (1 : ℤ) ≠ 0),
      intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, Complex.real_smul,
      discreteMomentumStep_def, Matrix.cons_val_zero, L, Int.cast_one, zpow_one, Complex.ofReal_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; intro h0; exact div_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0)
      Complex.I_ne_zero) hpi (by rw [← h0]; field_simp [hpi])
  · have hB0 (y : Vec3) : B 0 y 0 = 0 ∧ B 0 y 2 = (1 / 2) * y 0 := by
      have hfd := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        0).hasFDerivAt (x := y)).pow 2).const_mul (1 / 4 : ℝ)
      have hp0 (k : Fin 3) : partialReal k (fun z : Vec3 ↦ A 0 z 1) y =
          if k = 0 then (1 / 2) * y 0 else 0 := by
        rw [partialReal_def, show (fun z : Vec3 ↦ A 0 z 1) = fun z ↦ (1 / 4 : ℝ) *
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 z) ^ 2 from rfl,
          hfd.fderiv]; by_cases hk : k = 0 <;> simp [hk]; ring
      have hz (k l : Fin 3) (hl : l = 0 ∨ l = 2) : partialReal k (fun z ↦ A 0 z l) y = 0 := by
        rcases hl with rfl | rfl <;> simp [A, partialReal_def]
      simp only [B, curl3D_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail]
      exact ⟨by simp [hz 1 2 (Or.inr rfl), hp0 2], by simp [hp0 0, hz 1 0 (Or.inl rfl)]⟩
    have hm0 (k : ℕ) (hk : k = 1 ∨ k = 2) : Fourier.boxFourierCoeff L
        (fun s : Vec3 ↦ (s 0 : ℂ) ^ k) 0 = if k = 1 then 0 else ((L 0 : ℂ) ^ 2 / 12) := by
      rw [Fourier.boxFourierCoeff_coord_apply hL 0 (fun r : ℝ ↦ (r : ℂ) ^ k) 0]
      simp only [Pi.zero_apply, implies_true, ↓reduceIte]
      rw [show (L 0 : ℂ)⁻¹ * ∫ t in (-(L 0 / 2))..(L 0 / 2), Complex.exp (-Complex.I *
          (Fourier.boxWaveVector L 0 0 * t : ℝ)) * (t : ℂ) ^ k = Fourier.boxMoment (L 0) k 0 from
        by rw [Fourier.boxWaveVector_apply]; exact Fourier.boxMoment_eq_waveVector_integral _ k 0]
      rcases hk with rfl | rfl <;> simp [Fourier.boxMoment_one (hL 0) 0,
        Fourier.boxMoment_two (hL 0) 0, L]
    have hkerHF (τ : ℝ) : kernelHF 1 L (B 0) x₀ 0 τ 1 = -((τ / 3 : ℝ) : ℂ) := by
      rw [kernelHF_eq_boxFourierCoeff one_ne_zero]
      have hcross (s : Vec3) : (((s ⨯₃ B 0 (fun i ↦ x₀ i + s i * τ / 2)) 1 : ℝ) : ℂ) =
          (-(1 / 2 : ℂ)) • (s 0 : ℂ) ^ 1 + (-((τ / 4 : ℝ) : ℂ)) • (s 0 : ℂ) ^ 2 := by
        have hb := hB0 (fun i ↦ x₀ i + s i * τ / 2)
        simp only [cross_apply, Matrix.cons_val_one, hb.1, hb.2, x₀, smul_eq_mul]; push_cast; ring
      have hint1 : IntegrableOn (fun s : Vec3 ↦ (-(1 / 2 : ℂ)) • (s 0 : ℂ) ^ 1)
          (Fourier.centeredBox L) := integrableOn_centeredBox_of_continuous (E := ℂ)
        ((continuous_const : Continuous fun _ : Vec3 ↦ (-(1 / 2 : ℂ))).smul
          ((Complex.continuous_ofReal.comp (continuous_apply 0)).pow 1))
      have hint2 : IntegrableOn (fun s : Vec3 ↦ (-((τ / 4 : ℝ) : ℂ)) • (s 0 : ℂ) ^ 2)
          (Fourier.centeredBox L) := integrableOn_centeredBox_of_continuous (E := ℂ)
        ((continuous_const : Continuous fun _ : Vec3 ↦ (-((τ / 4 : ℝ) : ℂ))).smul
          ((Complex.continuous_ofReal.comp (continuous_apply 0)).pow 2))
      rw [funext hcross, Fourier.boxFourierCoeff_add hint1 hint2, Fourier.boxFourierCoeff_smul,
        Fourier.boxFourierCoeff_smul, hm0 1 (Or.inl rfl), hm0 2 (Or.inr rfl)]; simp [L]; ring
    simp_rw [hkerHF]; rw [show (fun τ : ℝ ↦ ((τ / 2 : ℝ) : ℂ) * -((τ / 3 : ℝ) : ℂ)) =
        fun τ : ℝ ↦ ((-(τ ^ 2 / 6 : ℝ) : ℝ) : ℂ) from funext fun _ ↦ by push_cast; ring,
      intervalIntegral_neg1_1_ofReal]
    have hd : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ -(u ^ 3 / 18))
        (-(τ ^ 2 / 6)) τ :=
      fun τ _ ↦ by convert ((hasDerivAt_pow 3 τ).div_const (18 : ℝ)).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.pow 2 |>.div_const 6).neg.intervalIntegrable (-1) 1)]; norm_num

end EvolutionEquationAndProperties

end Papers.arxiv_2208_09208

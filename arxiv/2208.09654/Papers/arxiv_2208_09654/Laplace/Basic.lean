module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "Integral transforms characterized by convolution", arXiv:2208.09654 (v1),
https://arxiv.org/abs/2208.09654. Original paper copyright (c) 2022 Mateusz Krukowski, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/


public import PaperLib.MeasureTheory.Measure.Semifinite
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Laplace Transform, Laplace Convolution, and du Bois--Reymond Lemma

Formalization of the Laplace transform, causal Laplace convolution on $(0, \infty)$, and the
du Bois--Reymond density lemma (repaired with semifiniteness together with sharp non-semifinite
and non-$\sigma$-finite counterexamples) from Section 3 of Mateusz Krukowski, *"Integral
transforms characterized by convolution"* (`arXiv:2208.09654v1`, lines 343--383).

## Main declarations

- `Papers.arxiv_2208_09654.posRealMeasure`, `Papers.arxiv_2208_09654.posRealMeasure_def`:
  Lebesgue measure restricted to `(0, ∞)`.
- `Papers.arxiv_2208_09654.eq_zero_of_forall_dense_integral_mul_eq_zero`,
  `Papers.arxiv_2208_09654.exists_dense_integral_mul_eq_zero_ne_zero_of_not_isSemifinite`,
  `Papers.arxiv_2208_09654.isSemifinite_iff_forall_dense_integral_mul_eq_zero`,
  `Papers.arxiv_2208_09654.exists_not_sigmaFinite_dense_integral_mul_eq_zero_ne_zero`:
  sharp semifinite du Bois--Reymond density lemma, converse for
  non-semifinite measures, iff characterization, and non-σ-finite counterexample.
- `Papers.arxiv_2208_09654.laplaceConv`, `Papers.arxiv_2208_09654.laplaceConv_ae_eq`,
  `Papers.arxiv_2208_09654.norm_laplaceConv_le`, `Papers.arxiv_2208_09654.laplaceConv_comm`:
  Laplace convolution on `L¹((0, ∞))`.
- `Papers.arxiv_2208_09654.laplaceEval`, `Papers.arxiv_2208_09654.laplaceEval_laplaceConv`,
  `Papers.arxiv_2208_09654.tendsto_laplaceEval_atTop`,
  `Papers.arxiv_2208_09654.tendsto_nhdsWithin_zero_laplaceEval_indicator_Ioo`,
  `Papers.arxiv_2208_09654.not_tendsto_cocompact_Ioi_laplaceEval_indicator_Ioo`,
  `Papers.arxiv_2208_09654.tendsto_cocompact_laplaceEval`,
  `Papers.arxiv_2208_09654.continuousOn_laplaceEval`,
  `Papers.arxiv_2208_09654.eq_of_forall_laplaceEval_eq`,
  `Papers.arxiv_2208_09654.exists_laplaceEval_ne_zero`,
  `Papers.arxiv_2208_09654.laplaceTransform`,
  `Papers.arxiv_2208_09654.norm_laplaceTransform_le`,
  `Papers.arxiv_2208_09654.laplaceTransform_laplaceConv`,
  `Papers.arxiv_2208_09654.laplaceTransformLpTop`,
  `Papers.arxiv_2208_09654.laplaceTransformMeasLpTop`: pointwise, `C₀([0, ∞), ℂ)`, and bounded
  Laplace transform operators, boundary behavior at `0⁺`, and convolution multiplicativity.

## Source correspondence & formalization notes

`main.tex` (Section 3, lines 343--383): `\label{Laplaceconvolution}`
(351--355), `\label{Laplaceconv}` (358--362), `\label{duBoisReymondlemma}` (369--383).
Note: Lemma 6 omits semifiniteness (and fails on non-semifinite measures such as `volume + ∞ • δ₀`);
also `C₀(ℝ₊)` in line 347 requires `[0, ∞)` since `laplaceEval (1_{(0,1)}) y → 1` as `y → 0⁺`;
see `Papers/arxiv_2208_09654/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_09654

open scoped Convolution ENNReal NNReal Topology ZeroAtInfty
open Filter MeasureTheory Set

/-! ### 1. Positive Half-Line Carrier and Repaired du Bois--Reymond Lemma -/

section HalfLineAndDuBoisReymond

/-- Canonical Lebesgue measure restricted to the positive half-line `(0, ∞)`. -/
noncomputable def posRealMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

/-- Definitional equality for `posRealMeasure`. -/
theorem posRealMeasure_def : posRealMeasure = volume.restrict (Set.Ioi (0 : ℝ)) := rfl

instance instSigmaFinitePosRealMeasure : SigmaFinite posRealMeasure := by
  rw [posRealMeasure_def]; infer_instance

instance instIsSeparablePosRealMeasure : IsSeparable posRealMeasure := by
  rw [posRealMeasure_def]; infer_instance

instance instNeZeroPosRealMeasure : NeZero posRealMeasure := ⟨by
  intro h; have h1 : posRealMeasure (Set.Ioo (0 : ℝ) 1) = 0 := by rw [h]; rfl
  rw [posRealMeasure_def, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero] at h1
  norm_num at h1⟩

/-- **Sharp semifinite du Bois--Reymond density lemma**: on a semifinite measure space, if
`g ∈ L∞(μ)` satisfies `∫ x, f x * g x ∂μ = 0` for all `f` in a dense subset `D ⊆ L¹(μ)`, then
`g = 0`. -/
theorem eq_zero_of_forall_dense_integral_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsSemifinite μ] {g : Lp ℂ ∞ μ} {D : Set (Lp ℂ 1 μ)}
    (hD : Dense D) (hint : ∀ f ∈ D, ∫ x, f x * g x ∂μ = 0) : g = 0 := by
  let T : Lp ℂ 1 μ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x, f x * g x ∂μ
        map_add' := fun f₁ f₂ ↦ by
          have hadd : (fun x ↦ (f₁ + f₂) x * g x) =ᵐ[μ] fun x ↦ f₁ x * g x + f₂ x * g x :=
            (Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, add_mul]
          rw [integral_congr_ae hadd]
          exact integral_add ((Lp.memLp f₁).integrable_mul (Lp.memLp g))
            ((Lp.memLp f₂).integrable_mul (Lp.memLp g))
        map_smul' := fun c f ↦ by
          have hsmul : (fun x ↦ (c • f) x * g x) =ᵐ[μ] fun x ↦ c * (f x * g x) :=
            (Lp.coeFn_smul c f).mono fun x hx ↦ by
              dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hsmul, integral_const_mul]
          rfl }
      ‖g‖ fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hint_fg : Integrable (fun x ↦ f x * g x) μ :=
          (Lp.memLp f).integrable_mul (Lp.memLp g)
        have hnorm_ae : (fun x ↦ ‖f x * g x‖) =ᵐ[μ] fun x ↦ ‖f x‖ * ‖g x‖ :=
          Eventually.of_forall fun x ↦ norm_mul _ _
        calc
          ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := integral_congr_ae hnorm_ae
          _ ≤ ∫ x, ‖f x‖ * ‖g‖ ∂μ := by
              refine integral_mono_ae (hint_fg.norm.congr hnorm_ae)
                ((L1.integrable_coeFn f).norm.mul_const ‖g‖) ?_
              exact (Lp.ae_norm_le_norm_top g).mono fun x hx ↦
                mul_le_mul_of_nonneg_left hx (norm_nonneg _)
          _ = ‖g‖ * ‖f‖ := by
              rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm]
  have hT_zero : ∀ f : Lp ℂ 1 μ, ∫ x, f x * g x ∂μ = 0 := fun f ↦
    congrFun (Continuous.ext_on hD T.continuous continuous_const fun u hu ↦ hint u hu) f
  by_contra hg0
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  let g₀ : Ω → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_sm : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hg₀_ae : g₀ =ᵐ[μ] g := (Lp.aestronglyMeasurable g).ae_eq_mk.symm
  let S : Set Ω := {x | ‖g‖ / 2 < ‖g₀ x‖}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hg₀_sm.norm.measurable
  have hS_pos : 0 < μ S := by
    rw [pos_iff_ne_zero]
    intro hS0
    have hle : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ / 2 := by
      filter_upwards [hg₀_ae.symm, compl_mem_ae_iff.mpr hS0] with x hx1 hx2
      rw [hx1]
      exact not_lt.mp hx2
    have hnorm_le : ‖g‖ ≤ ‖g‖ / 2 := Lp.norm_top_le_of_ae_bound (by positivity) hle
    linarith
  obtain ⟨B, hB_meas, hBS, hB_pos, hB_top⟩ :=
    MeasureTheory.isSemifinite_iff.mp ‹IsSemifinite μ› hS_meas hS_pos
  let fFun : Ω → ℂ := B.indicator (fun x ↦ star (g₀ x))
  have hf_int : Integrable fFun μ := by
    have hdom : Integrable (B.indicator fun _ ↦ ‖g‖) μ :=
      (integrableOn_const hB_top.ne).integrable_indicator hB_meas
    refine hdom.mono' (hg₀_sm.star.indicator hB_meas).aestronglyMeasurable ?_
    filter_upwards [hg₀_ae, Lp.ae_norm_le_norm_top g] with x hx1 hx2
    by_cases hxB : x ∈ B
    · simp only [fFun, Set.indicator_of_mem hxB, norm_star]
      exact hx1 ▸ hx2
    · simp only [fFun, Set.indicator_of_notMem hxB, norm_zero, le_refl]
  have hf_mem : MemLp fFun 1 μ := memLp_one_iff_integrable.mpr hf_int
  let f : Lp ℂ 1 μ := hf_mem.toLp fFun
  have hint_f : Integrable (fun x ↦ f x * g x) μ := (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hre_zero : (∫ x, f x * g x ∂μ).re = 0 := by rw [hT_zero f, Complex.zero_re]
  have hre_eq : (∫ x, f x * g x ∂μ).re = ∫ x, (f x * g x).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint_f).symm
  have hre_le : ∫ x, B.indicator (fun _ ↦ (‖g‖ / 2) ^ 2) x ∂μ ≤ ∫ x, (f x * g x).re ∂μ := by
    refine integral_mono_ae ((integrableOn_const hB_top.ne).integrable_indicator hB_meas)
      hint_f.re ?_
    filter_upwards [hf_mem.coeFn_toLp, hg₀_ae] with x hfx hgx
    rw [hfx, ← hgx]
    by_cases hxB : x ∈ B
    · simp only [fFun, Set.indicator_of_mem hxB]
      have hmul_re : (star (g₀ x) * g₀ x).re = ‖g₀ x‖ ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hmul_re]
      have hlt : ‖g‖ / 2 < ‖g₀ x‖ := hBS hxB
      exact sq_le_sq' (by linarith) hlt.le
    · simp only [fFun, Set.indicator_of_notMem hxB, zero_mul, Complex.zero_re, le_refl]
  have hconst_int : ∫ x, B.indicator (fun _ ↦ (‖g‖ / 2) ^ 2) x ∂μ =
      μ.real B * (‖g‖ / 2) ^ 2 := by
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul]
  have hB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hB_pos.ne' hB_top.ne
  have hprod_pos : 0 < μ.real B * (‖g‖ / 2) ^ 2 := mul_pos hB_real_pos (by positivity)
  linarith

/-- Sharp converse for non-semifinite measures: if `μ` is not semifinite, there exists a nonzero
`g ∈ L∞(μ)` whose product with every `f ∈ L¹(μ)` has zero integral. -/
theorem exists_dense_integral_mul_eq_zero_ne_zero_of_not_isSemifinite
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : ¬ IsSemifinite μ) :
    ∃ g : Lp ℂ ∞ μ, g ≠ 0 ∧ ∀ f : Lp ℂ 1 μ, ∫ x, f x * g x ∂μ = 0 := by
  obtain ⟨A, hA⟩ :=
    not_not.mp (MeasureTheory.isSemifinite_iff_not_exists_isPurelyInfiniteSet.not.mp hμ)
  obtain ⟨hA_meas, hA_top, hA_dich⟩ := MeasureTheory.Measure.isPurelyInfiniteSet_iff.mp hA
  let gFun : Ω → ℂ := A.indicator (fun _ ↦ (1 : ℂ))
  have hg_mem : MemLp gFun ∞ μ :=
    memLp_top_of_bound (stronglyMeasurable_const.indicator hA_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [gFun, hx])
  let g : Lp ℂ ∞ μ := hg_mem.toLp gFun
  refine ⟨g, fun hg0 ↦ ?_, fun f ↦ ?_⟩
  · have hg' : (g : Ω → ℂ) =ᵐ[μ] 0 := by rw [hg0]; exact Lp.coeFn_zero _ _ _
    have hzero : gFun =ᵐ[μ] fun _ ↦ (0 : ℂ) := hg_mem.coeFn_toLp.symm.trans hg'
    have hA_zero : μ A = 0 := measure_mono_null
      (show A ⊆ {x | gFun x ≠ 0} from fun x hx ↦ by simp [gFun, hx])
      (by simpa only [ne_eq] using ae_iff.mp hzero)
    rw [hA_top] at hA_zero
    exact ENNReal.top_ne_zero hA_zero
  · let f₀ : Ω → ℂ := (Lp.aestronglyMeasurable f).mk f
    have hf₀_sm : StronglyMeasurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hf₀_ae : f₀ =ᵐ[μ] f := (Lp.aestronglyMeasurable f).ae_eq_mk.symm
    let B : ℕ → Set Ω := fun n ↦ A ∩ {x | ((n : ℝ) + 1)⁻¹ < ‖f₀ x‖}
    have hBn_zero : ∀ n : ℕ, μ (B n) = 0 := by
      intro n
      have hBn_meas : MeasurableSet (B n) :=
        hA_meas.inter (measurableSet_lt measurable_const hf₀_sm.norm.measurable)
      rcases hA_dich hBn_meas Set.inter_subset_left with h0 | htop
      · exact h0
      · exfalso
        let c : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) + 1)⁻¹
        have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
        have hle : c * μ (B n) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := calc
          c * μ (B n) = ∫⁻ _ in B n, c ∂μ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in B n, ‖f₀ x‖ₑ ∂μ := by
              refine setLIntegral_mono_ae hf₀_sm.eNorm.aemeasurable.restrict
                (Eventually.of_forall fun x hx ↦ ?_)
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hx.2.le
          _ ≤ ∫⁻ x, ‖f₀ x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
          _ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
              lintegral_congr_ae (hf₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
        rw [htop, ENNReal.mul_top hc_pos.ne'] at hle
        exact (L1.integrable_coeFn f).2.ne (top_le_iff.mp hle)
    have hU_zero : μ (⋃ n : ℕ, B n) = 0 := measure_iUnion_null hBn_zero
    have hprod_ae : (fun x ↦ f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hf₀_ae.symm, hg_mem.coeFn_toLp, compl_mem_ae_iff.mpr hU_zero] with
        x hfx hgx hxU
      rw [Pi.zero_apply, hfx, hgx]
      by_cases hxA : x ∈ A
      · have hf₀_zero : f₀ x = 0 := by
          by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
          rw [one_div] at hn
          exact hxU (Set.mem_iUnion.mpr ⟨n, hxA, hn⟩)
        simp [hf₀_zero]
      · simp [gFun, hxA]
    rw [integral_congr_ae hprod_ae]
    simp only [Pi.zero_apply, integral_zero]

/-- Characterization of semifinite measures via the du Bois--Reymond density property: `μ` is
semifinite if and only if every `g ∈ L∞(μ)` orthogonal to a dense subset `D ⊆ L¹(μ)` is zero. -/
theorem isSemifinite_iff_forall_dense_integral_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) :
    IsSemifinite μ ↔
      ∀ (g : Lp ℂ ∞ μ) (D : Set (Lp ℂ 1 μ)),
        Dense D → (∀ f ∈ D, ∫ x, f x * g x ∂μ = 0) → g = 0 := by
  refine ⟨fun _ g D hD hint ↦ eq_zero_of_forall_dense_integral_mul_eq_zero hD hint, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨g, hg0, hint⟩ := exists_dense_integral_mul_eq_zero_ne_zero_of_not_isSemifinite hnot
  exact hg0 (h g Set.univ dense_univ fun f _ ↦ hint f)

/-- Counterexample showing σ-finiteness (and semifiniteness) cannot be omitted from the
du Bois--Reymond lemma: on `μ = volume + ∞ • δ₀`, `1_{{0}}` is nonzero in `L∞(μ)` yet
orthogonal to all of `L¹(μ)`. -/
theorem exists_not_sigmaFinite_dense_integral_mul_eq_zero_ne_zero :
    ∃ (μ : Measure ℝ), ¬ SigmaFinite μ ∧ ∃ (D : Set (Lp ℂ 1 μ)) (g : Lp ℂ ∞ μ),
      Dense D ∧ (∀ f ∈ D, ∫ x, f x * g x ∂μ = 0) ∧ g ≠ 0 := by
  let μ : Measure ℝ := volume + (⊤ : ℝ≥0∞) • Measure.dirac (0 : ℝ)
  have hμ0 : μ {0} = ⊤ := by simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
  have hnot_sf : ¬ SigmaFinite μ := fun _ ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp
      ((MeasureTheory.iUnion_spanningSets μ).symm ▸ Set.mem_univ (0 : ℝ))
    have hle := (measure_mono (Set.singleton_subset_iff.mpr hn) : μ {0} ≤ _)
    rw [hμ0] at hle; exact (MeasureTheory.measure_spanningSets_lt_top μ n).not_ge hle
  let gFun : ℝ → ℂ := ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℂ))
  have hg_mem : MemLp gFun ∞ μ := memLp_top_of_bound (stronglyMeasurable_const.indicator
    (measurableSet_singleton (0 : ℝ))).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      by_cases hx : x = 0 <;> simp [gFun, hx])
  let g : Lp ℂ ∞ μ := hg_mem.toLp gFun
  refine ⟨μ, hnot_sf, Set.univ, g, dense_univ, fun f _ ↦ ?_, fun hg0 ↦ ?_⟩
  · have hf0 : f 0 = 0 := by
      by_contra hne
      have h1 : ‖f 0‖ₑ * μ {0} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := calc
        ‖f 0‖ₑ * μ {0} = ∫⁻ _ in ({0} : Set ℝ), ‖f 0‖ₑ ∂μ := (setLIntegral_const _ _).symm
        _ = ∫⁻ x in ({0} : Set ℝ), ‖f x‖ₑ ∂μ := setLIntegral_congr_fun
            (measurableSet_singleton 0) fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]
        _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      rw [hμ0, ENNReal.mul_top (eNorm_pos.mpr hne).ne'] at h1
      exact (L1.integrable_coeFn f).2.ne (top_le_iff.mp h1)
    have hprod_ae : (fun x ↦ f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [Pi.zero_apply, hx]; by_cases h0 : x = 0
      · subst h0; simp [hf0]
      · simp [gFun, h0]
    rw [integral_congr_ae hprod_ae]; simp only [Pi.zero_apply, integral_zero]
  · have hg' : (g : ℝ → ℂ) =ᵐ[μ] 0 := by rw [hg0]; exact Lp.coeFn_zero _ _ _
    have hzero : gFun =ᵐ[μ] fun _ ↦ (0 : ℂ) := hg_mem.coeFn_toLp.symm.trans hg'
    have h0_zero : μ {0} = 0 := measure_mono_null
      (show ({0} : Set ℝ) ⊆ {x | gFun x ≠ 0} from fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]; simp [gFun])
      (by simpa only [ne_eq] using ae_iff.mp hzero)
    rw [hμ0] at h0_zero; exact ENNReal.top_ne_zero h0_zero

end HalfLineAndDuBoisReymond

/-! ### 2. Laplace Convolution on `L¹((0, ∞))` -/

section LaplaceConvolution

private lemma integral_posReal_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : ℝ → F) :
    ∫ x, φ x ∂posRealMeasure = ∫ x in Set.Ioi (0 : ℝ), φ x ∂volume := rfl

/-- On subsets of `(0, ∞)`, `posRealMeasure` agrees with Lebesgue measure `volume`. -/
theorem posRealMeasure_Ioi_subset {s : Set ℝ} (hs : s ⊆ Set.Ioi (0 : ℝ)) :
    posRealMeasure s = volume s := by
  rw [posRealMeasure_def, Measure.restrict_apply' measurableSet_Ioi, Set.inter_eq_left.mpr hs]

/-- Extending `f : Lp ℂ 1 posRealMeasure` by `0` outside `(0, ∞)` yields an `Integrable` function
on `ℝ` with respect to `volume`. -/
theorem integrable_indicator_posReal (f : Lp ℂ 1 posRealMeasure) :
    Integrable ((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ)) volume := by
  rw [← memLp_one_iff_integrable, memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]
  exact Lp.memLp f

private lemma integral_norm_indicator_posReal (f : Lp ℂ 1 posRealMeasure) :
    ∫ x, ‖(Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) x‖ ∂volume = ‖f‖ := by
  have h : (fun x ↦ ‖(Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) x‖) =
      (Set.Ioi (0 : ℝ)).indicator (fun y ↦ ‖f y‖) := by
    ext x; by_cases hx : x ∈ Set.Ioi (0 : ℝ) <;> simp [hx]
  rw [h, integral_indicator measurableSet_Ioi, ← integral_posReal_eq, L1.norm_eq_integral_norm]

private lemma laplaceConv_convolution_integrable (f g : Lp ℂ 1 posRealMeasure) :
    Integrable ((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) volume :=
  (integrable_indicator_posReal f).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (integrable_indicator_posReal g)

private lemma laplaceConv_convolution_norm_integral_le (f g : Lp ℂ 1 posRealMeasure) :
    ∫ x, ‖((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) x‖ ∂volume ≤ ‖f‖ * ‖g‖ := by
  set fExt := (Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ)
  set gExt := (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)
  have hnorm_prod : Integrable (fun p : ℝ × ℝ ↦ ‖fExt p.2‖ * ‖gExt (p.1 - p.2)‖)
      (volume.prod volume) := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      (integrable_indicator_posReal f).norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        (integrable_indicator_posReal g).norm
  calc
    ∫ x, ‖(fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gExt) x‖ ∂volume
        ≤ ∫ x, ∫ t, ‖fExt t‖ * ‖gExt (x - t)‖ ∂volume ∂volume :=
          integral_mono (laplaceConv_convolution_integrable f g).norm hnorm_prod.integral_prod_left
            fun x ↦ by
              dsimp only; rw [convolution_mul]
              exact (norm_integral_le_integral_norm _).trans_eq
                (integral_congr_ae (Eventually.of_forall fun t ↦ norm_mul _ _))
    _ = ∫ t, ∫ x, ‖fExt t‖ * ‖gExt (x - t)‖ ∂volume ∂volume := integral_integral_swap hnorm_prod
    _ = ∫ t, ‖fExt t‖ * ‖g‖ ∂volume := by
          simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖gExt x‖)]
          simp only [gExt, integral_norm_indicator_posReal g]
    _ = ‖f‖ * ‖g‖ := by rw [integral_mul_const, integral_norm_indicator_posReal f]

private lemma laplaceConv_convolution_eq_intervalIntegral (f g : Lp ℂ 1 posRealMeasure)
    {x : ℝ} (hx : 0 < x) :
    ((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) x = ∫ u in (0 : ℝ)..x, f u * g (x - u) := by
  rw [convolution_mul, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) x
  · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu.1),
      Set.indicator_of_mem (show x - u ∈ Set.Ioi (0 : ℝ) from sub_pos.mpr hu.2)]
  · rw [Set.indicator_of_notMem hu]; rcases le_or_gt u 0 with hu0 | hu0
    · simp [not_lt.mpr hu0]
    · simp [not_lt.mpr (sub_nonpos.mpr (by by_contra hlt; exact hu ⟨hu0, not_le.mp hlt⟩ : x ≤ u))]

private lemma laplaceConv_convolution_eq_zero_of_nonpos (f g : Lp ℂ 1 posRealMeasure)
    {x : ℝ} (hx : x ≤ 0) :
    ((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) x = 0 := by
  rw [convolution_mul]
  simp_rw [show ∀ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) t *
      (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ) (x - t) = 0 from fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · simp [not_lt.mpr ht]
    · simp [not_lt.mpr (by linarith : x - t ≤ 0)], integral_zero]

/-- Integrability of the extended convolution on `(0, ∞)` defining Laplace convolution. -/
theorem memLp_laplaceConv (f g : Lp ℂ 1 posRealMeasure) :
    MemLp ((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) 1 posRealMeasure :=
  memLp_one_iff_integrable.mpr (laplaceConv_convolution_integrable f g).integrableOn

private lemma laplaceConvToLp_comm (f g : Lp ℂ 1 posRealMeasure) :
    (memLp_laplaceConv f g).toLp _ = (memLp_laplaceConv g f).toLp _ := by
  apply Lp.ext
  have hconv := convolution_symm (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ by
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      exact mul_comm y x)
    (f := (Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ))
    (f' := (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) (μ := volume)
  filter_upwards [(memLp_laplaceConv f g).coeFn_toLp, (memLp_laplaceConv g f).coeFn_toLp] with
    x h1 h2; rw [h1, h2, hconv]

private lemma laplaceConvToLp_add_right (f g₁ g₂ : Lp ℂ 1 posRealMeasure) :
    (memLp_laplaceConv f (g₁ + g₂)).toLp _ =
      (memLp_laplaceConv f g₁).toLp _ + (memLp_laplaceConv f g₂).toLp _ := Lp.ext (by
  set fExt := (Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ)
  set g₁Ext := (Set.Ioi (0 : ℝ)).indicator (g₁ : ℝ → ℂ)
  set g₂Ext := (Set.Ioi (0 : ℝ)).indicator (g₂ : ℝ → ℂ)
  have hconv : (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Set.Ioi (0 : ℝ)).indicator (⇑(g₁ + g₂))) =
      (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g₁Ext + g₂Ext)) :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl
      (((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).mp (show ((g₁ + g₂ :
        Lp ℂ 1 posRealMeasure) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)]
        (g₁ : ℝ → ℂ) + (g₂ : ℝ → ℂ) from Lp.coeFn_add g₁ g₂)).trans
          (EventuallyEq.of_eq (Set.indicator_add' _ _ _)))
  have hsum_pos : (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g₁Ext + g₂Ext)) =ᵐ[posRealMeasure]
      (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g₁Ext) +
        (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g₂Ext) :=
    ae_restrict_of_ae (s := Set.Ioi 0) (((integrable_indicator_posReal f).ae_convolution_exists
      (ContinuousLinearMap.mul ℂ ℂ) (integrable_indicator_posReal g₁)).and
      ((integrable_indicator_posReal f).ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ)
        (integrable_indicator_posReal g₂)) |>.mono fun _ ⟨h₁, h₂⟩ ↦ h₁.distrib_add h₂)
  filter_upwards [(memLp_laplaceConv f (g₁ + g₂)).coeFn_toLp,
    Lp.coeFn_add ((memLp_laplaceConv f g₁).toLp _) ((memLp_laplaceConv f g₂).toLp _),
    hsum_pos, (memLp_laplaceConv f g₁).coeFn_toLp, (memLp_laplaceConv f g₂).coeFn_toLp] with
    x hx1 hx2 hsum hx3 hx4
  rw [hx1, hx2, Pi.add_apply, hx3, hx4, hconv]; exact hsum)

private lemma laplaceConvToLp_smul_right (c : ℂ) (f g : Lp ℂ 1 posRealMeasure) :
    (memLp_laplaceConv f (c • g)).toLp _ = c • (memLp_laplaceConv f g).toLp _ := Lp.ext (by
  set fExt := (Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ)
  set gExt := (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)
  have hsmul : (Set.Ioi (0 : ℝ)).indicator (c • (g : ℝ → ℂ)) = c • gExt := by
    ext x; by_cases hx : x ∈ Set.Ioi (0 : ℝ) <;> simp [gExt, hx]
  have hconv : (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Set.Ioi (0 : ℝ)).indicator (⇑(c • g))) =
      c • (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gExt) := by
    rw [convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl
      (((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).mp (show ((c • g :
        Lp ℂ 1 posRealMeasure) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)] c • (g : ℝ → ℂ) from
        Lp.coeFn_smul c g)).trans (EventuallyEq.of_eq hsmul)), convolution_smul]
  filter_upwards [(memLp_laplaceConv f (c • g)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_laplaceConv f g).toLp _), (memLp_laplaceConv f g).coeFn_toLp] with
    x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, hconv, Pi.smul_apply])

private lemma norm_laplaceConvToLp_le (f g : Lp ℂ 1 posRealMeasure) :
    ‖(memLp_laplaceConv f g).toLp _‖ ≤ ‖f‖ * ‖g‖ := by
  rw [L1.norm_eq_integral_norm]
  calc
    ∫ x, ‖((memLp_laplaceConv f g).toLp _ : ℝ → ℂ) x‖ ∂posRealMeasure
        = ∫ x, ‖((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) x‖ ∂posRealMeasure :=
          integral_congr_ae ((memLp_laplaceConv f g).coeFn_toLp.mono fun x hx ↦ by
            dsimp only; rw [hx])
    _ ≤ ∫ x, ‖((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) x‖ ∂volume :=
          setIntegral_le_integral (laplaceConv_convolution_integrable f g).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ ‖f‖ * ‖g‖ := laplaceConv_convolution_norm_integral_le f g

/-- **Laplace convolution** on `L¹((0, ∞))`, given almost everywhere by
`(f ⋆_L g)(x) = ∫ u in 0..x, f u * g (x - u)`. -/
noncomputable def laplaceConv :
    Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ 1 posRealMeasure :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ (memLp_laplaceConv f g).toLp _
          map_add' := fun g₁ g₂ ↦ by exact laplaceConvToLp_add_right f g₁ g₂
          map_smul' := fun c g ↦ by
            simpa only [RingHom.id_apply] using laplaceConvToLp_smul_right c f g }
      map_add' := fun f₁ f₂ ↦ by
        ext1 g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [laplaceConvToLp_comm (f₁ + f₂) g, laplaceConvToLp_add_right,
          laplaceConvToLp_comm g f₁, laplaceConvToLp_comm g f₂]
      map_smul' := fun c f ↦ by
        ext1 g; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [laplaceConvToLp_comm (c • f) g, laplaceConvToLp_smul_right, laplaceConvToLp_comm g f] }
    1 fun f g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [one_mul] using norm_laplaceConvToLp_le f g

/-- Definitional equality for `laplaceConv`. -/
theorem laplaceConv_def (f g : Lp ℂ 1 posRealMeasure) :
    laplaceConv f g = (memLp_laplaceConv f g).toLp
      ((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) := by
  simp only [laplaceConv, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Evaluation formula for `laplaceConv` as an `L¹` class on `(0, ∞)`. -/
@[simp, grind =]
theorem laplaceConv_apply (f g : Lp ℂ 1 posRealMeasure) :
    laplaceConv f g = (memLp_laplaceConv f g).toLp
      ((Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)) := laplaceConv_def f g

/-- Almost-everywhere pointwise integral formula for `laplaceConv` matching
`\eqref{Laplaceconvolution}`: for `posRealMeasure`-a.e. `x`,
`laplaceConv f g x = ∫ u in (0 : ℝ)..x, f u * g (x - u)`. -/
theorem laplaceConv_ae_eq (f g : Lp ℂ 1 posRealMeasure) :
    ∀ᵐ x ∂posRealMeasure, laplaceConv f g x = ∫ u in (0 : ℝ)..x, f u * g (x - u) := by
  filter_upwards [(memLp_laplaceConv f g).coeFn_toLp,
    (show ∀ᵐ x ∂posRealMeasure, x ∈ Set.Ioi (0 : ℝ) from
      ae_restrict_mem measurableSet_Ioi)] with x hx1 hx2
  rw [laplaceConv_def f g, hx1, laplaceConv_convolution_eq_intervalIntegral f g hx2]

/-- **Young's inequality** for Laplace convolution: `‖laplaceConv f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_laplaceConv_le (f g : Lp ℂ 1 posRealMeasure) : ‖laplaceConv f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [laplaceConv_def f g]; exact norm_laplaceConvToLp_le f g

/-- Commutativity of Laplace convolution. -/
theorem laplaceConv_comm (f g : Lp ℂ 1 posRealMeasure) : laplaceConv f g = laplaceConv g f := by
  rw [laplaceConv_def f g, laplaceConv_def g f]; exact laplaceConvToLp_comm f g

end LaplaceConvolution

/-! ### 3. The Laplace Transform and Multiplicativity -/

section LaplaceTransform

/-- Pointwise **Laplace transform** of `f ∈ L¹((0, ∞))` at `z ∈ ℂ`:
`laplaceEval f z = ∫ x, Complex.exp (-z * x) * f x ∂posRealMeasure`. -/
noncomputable def laplaceEval (f : Lp ℂ 1 posRealMeasure) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (-z * x) * f x ∂posRealMeasure

/-- Definitional equality for `laplaceEval`. -/
theorem laplaceEval_def :
    laplaceEval = fun f z ↦ ∫ x, Complex.exp (-z * x) * f x ∂posRealMeasure := rfl

/-- Evaluation formula for `laplaceEval`. -/
@[simp, grind =]
theorem laplaceEval_apply (f : Lp ℂ 1 posRealMeasure) (z : ℂ) :
    laplaceEval f z = ∫ x, Complex.exp (-z * x) * f x ∂posRealMeasure := rfl

private lemma norm_exp_neg_mul_le_one {z : ℂ} (hz : 0 ≤ z.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-z * (x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hx

private lemma integrable_exp_neg_mul (f : Lp ℂ 1 posRealMeasure) {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * f x) posRealMeasure := by
  have hf_int := L1.integrable_coeFn f
  refine hf_int.norm.mono' (((by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (-z * (x : ℂ))).aestronglyMeasurable).mul hf_int.aestronglyMeasurable) ?_
  exact (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x hx ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_neg_mul_le_one hz hx.le)

/-- Linearity of `laplaceEval` under addition for `0 ≤ z.re`. -/
theorem laplaceEval_add (f g : Lp ℂ 1 posRealMeasure) {z : ℂ} (hz : 0 ≤ z.re) :
    laplaceEval (f + g) z = laplaceEval f z + laplaceEval g z := by
  simp only [laplaceEval_apply]
  have hadd : (fun x : ℝ ↦ Complex.exp (-z * x) * (f + g) x) =ᵐ[posRealMeasure]
      fun x : ℝ ↦ Complex.exp (-z * x) * f x + Complex.exp (-z * x) * g x :=
    (Lp.coeFn_add f g).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, mul_add]
  rw [integral_congr_ae hadd,
    integral_add (integrable_exp_neg_mul f hz) (integrable_exp_neg_mul g hz)]

/-- Linearity of `laplaceEval` under scalar multiplication. -/
theorem laplaceEval_smul (c : ℂ) (f : Lp ℂ 1 posRealMeasure) (z : ℂ) :
    laplaceEval (c • f) z = c * laplaceEval f z := by
  simp only [laplaceEval_apply]
  have hsmul : (fun x : ℝ ↦ Complex.exp (-z * x) * (c • f) x) =ᵐ[posRealMeasure]
      fun x : ℝ ↦ c * (Complex.exp (-z * x) * f x) :=
    (Lp.coeFn_smul c f).mono fun x hx ↦ by dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hsmul, integral_const_mul]

/-- Uniform bound on the closed right half-plane: `‖laplaceEval f z‖ ≤ ‖f‖` for `0 ≤ z.re`. -/
theorem norm_laplaceEval_le (f : Lp ℂ 1 posRealMeasure) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplaceEval f z‖ ≤ ‖f‖ := by
  rw [laplaceEval_apply, L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrable_exp_neg_mul f hz).norm (L1.integrable_coeFn f).norm ?_)
  exact (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x hx ↦ by
    dsimp only; rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_neg_mul_le_one hz hx.le)

/-- Riemann--Lebesgue-type decay at infinity for the real Laplace transform:
`laplaceEval f y → 0` as `y → +∞`. -/
theorem tendsto_laplaceEval_atTop (f : Lp ℂ 1 posRealMeasure) :
    Tendsto (fun y : ℝ ↦ laplaceEval f y) atTop (𝓝 0) := by
  have hf_int := L1.integrable_coeFn f
  have hmem : ∀ᵐ x ∂posRealMeasure, x ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hlim : ∀ᵐ (x : ℝ) ∂posRealMeasure,
      Tendsto (fun y : ℝ ↦ Complex.exp (-(y : ℂ) * (x : ℂ)) * f x) atTop (𝓝 0) := by
    filter_upwards [hmem] with x hx
    have hexp : (fun y : ℝ ↦ ‖Complex.exp (-(y : ℂ) * (x : ℂ))‖) =
        fun y : ℝ ↦ Real.exp (-x * y) := by
      ext y; rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]; ring_nf
    have hnorm : Tendsto (fun y : ℝ ↦ ‖Complex.exp (-(y : ℂ) * (x : ℂ))‖) atTop (𝓝 0) := by
      rw [hexp]; exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hx) tendsto_id)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_mul, zero_mul] using hnorm.mul_const ‖f x‖
  have hbound : ∀ᶠ y : ℝ in atTop, ∀ᵐ (x : ℝ) ∂posRealMeasure,
      ‖Complex.exp (-(y : ℂ) * (x : ℂ)) * f x‖ ≤ ‖f x‖ :=
    (eventually_ge_atTop (0 : ℝ)).mono fun y hy ↦ hmem.mono fun x hx ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_exp_neg_mul_le_one (by simpa only [Complex.ofReal_re] using hy) hx.le)
  simpa only [laplaceEval_apply, integral_zero] using
    tendsto_integral_filter_of_dominated_convergence
      (F := fun (y : ℝ) (x : ℝ) ↦ Complex.exp (-(y : ℂ) * (x : ℂ)) * f x) (fun x ↦ ‖f x‖)
      (Eventually.of_forall fun y : ℝ ↦ ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-(y : ℂ) * (x : ℂ))).aestronglyMeasurable).mul hf_int.aestronglyMeasurable)
      hbound hf_int.norm hlim

/-- Continuity of `laplaceEval f` on the closed right half-plane `{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_laplaceEval (f : Lp ℂ 1 posRealMeasure) :
    ContinuousOn (laplaceEval f) {z : ℂ | 0 ≤ z.re} := by
  have hf_int := L1.integrable_coeFn f
  refine continuousOn_of_dominated (bound := fun x ↦ ‖f x‖)
    (fun z _ ↦ ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-z * (x : ℂ))).aestronglyMeasurable).mul hf_int.aestronglyMeasurable)
    (fun z hz ↦ (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x hx ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_neg_mul_le_one hz hx.le))
    hf_int.norm (Eventually.of_forall fun x ↦
      ((by fun_prop : Continuous fun z : ℂ ↦ Complex.exp (-z * (x : ℂ)) * f x)).continuousOn)

/-- **Laplace convolution property** `\eqref{Laplaceconv}`: for all `f, g ∈ L¹((0, ∞))` and all
`z : ℂ` with `0 ≤ z.re`, `laplaceEval (laplaceConv f g) z = laplaceEval f z * laplaceEval g z`. -/
theorem laplaceEval_laplaceConv (f g : Lp ℂ 1 posRealMeasure) {z : ℂ} (hz : 0 ≤ z.re) :
    laplaceEval (laplaceConv f g) z = laplaceEval f z * laplaceEval g z := by
  set fExt := (Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ)
  set gExt := (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ fExt p.2 * gExt (p.1 - p.2))
      (volume.prod volume) := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      (integrable_indicator_posReal f).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
        (integrable_indicator_posReal g)
  have hexp_prod :
      Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-z * (p.1 : ℂ)) * (fExt p.2 * gExt (p.1 - p.2)))
        (volume.prod volume) := by
    refine hprod_int.norm.mono' (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-z * (p.1 : ℂ))).aestronglyMeasurable).mul hprod_int.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp1 : p.2 ∈ Set.Ioi (0 : ℝ)
    · by_cases hp2 : p.1 - p.2 ∈ Set.Ioi (0 : ℝ)
      · rw [norm_mul, norm_mul]
        exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (norm_exp_neg_mul_le_one hz (by linarith [hp1.out, hp2.out] : 0 ≤ p.1))
      · simp [gExt, Set.indicator_of_notMem hp2]
    · simp [fExt, Set.indicator_of_notMem hp1]
  have hL : laplaceEval (laplaceConv f g) z = ∫ x : ℝ, Complex.exp (-z * (x : ℂ)) *
      (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gExt) x ∂volume := by
    rw [laplaceEval_apply, integral_posReal_eq, setIntegral_congr_ae measurableSet_Ioi
      ((ae_imp_of_ae_restrict (memLp_laplaceConv f g).coeFn_toLp).mono fun x hx hxI ↦ by
        rw [laplaceConv_def f g, hx hxI]), ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · dsimp only [fExt, gExt]; simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, show (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gExt) x = 0
        from laplaceConv_convolution_eq_zero_of_nonpos f g (not_lt.mp hx), mul_zero]
  have hev (h : Lp ℂ 1 posRealMeasure) : laplaceEval h z =
      ∫ u : ℝ, Complex.exp (-z * (u : ℂ)) * (Set.Ioi (0 : ℝ)).indicator (h : ℝ → ℂ) u ∂volume := by
    rw [laplaceEval_apply, integral_posReal_eq, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      by_cases hu : u ∈ Set.Ioi (0 : ℝ) <;> simp [hu])
  calc
    laplaceEval (laplaceConv f g) z = ∫ x : ℝ, Complex.exp (-z * (x : ℂ)) *
        (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gExt) x ∂volume := hL
    _ = ∫ x : ℝ, ∫ u : ℝ, Complex.exp (-z * (x : ℂ)) * (fExt u * gExt (x - u)) ∂volume ∂volume :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [convolution_mul, integral_const_mul])
    _ = ∫ u : ℝ, ∫ x : ℝ, Complex.exp (-z * (x : ℂ)) * (fExt u * gExt (x - u)) ∂volume ∂volume :=
          integral_integral_swap hexp_prod
    _ = ∫ u : ℝ, (Complex.exp (-z * (u : ℂ)) * fExt u) *
          ∫ v : ℝ, Complex.exp (-z * (v : ℂ)) * gExt v ∂volume ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
          rw [← integral_add_right_eq_self
            (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (fExt u * gExt (x - u))) u]
          simp_rw [show (fun v : ℝ ↦ Complex.exp (-z * ↑(v + u)) * (fExt u * gExt (v + u - u))) =
            fun v : ℝ ↦ (Complex.exp (-z * (u : ℂ)) * fExt u) *
              (Complex.exp (-z * (v : ℂ)) * gExt v) from funext fun v ↦ by
                rw [add_sub_cancel_right]; push_cast; rw [mul_add, Complex.exp_add]; ring,
            integral_const_mul]
    _ = laplaceEval f z * laplaceEval g z := by rw [integral_mul_const, hev f, hev g]

/-- Laplace evaluation of the indicator function of `(0, t]` equals the interval integral
`∫ x in (0 : ℝ)..t, Complex.exp (-z * x)`. -/
theorem laplaceEval_indicator_Ioc (z : ℂ) {t : ℝ} (ht : 0 < t) :
    let hμ : posRealMeasure (Set.Ioc (0 : ℝ) t) ≠ ⊤ := by
      rw [posRealMeasure_Ioi_subset Set.Ioc_subset_Ioi_self, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    laplaceEval (indicatorConstLp 1 measurableSet_Ioc hμ (1 : ℂ)) z =
      ∫ x in (0 : ℝ)..t, Complex.exp (-z * x) := by
  intro hμ
  have hae : (fun x : ℝ ↦ Complex.exp (-z * x) *
        (indicatorConstLp 1 measurableSet_Ioc hμ (1 : ℂ) : ℝ → ℂ) x) =ᵐ[
        volume.restrict (Set.Ioi 0)]
      (Set.Ioc (0 : ℝ) t).indicator (fun x : ℝ ↦ Complex.exp (-z * x)) :=
    (show ⇑(indicatorConstLp 1 measurableSet_Ioc hμ (1 : ℂ)) =ᵐ[volume.restrict (Set.Ioi 0)] _
      from indicatorConstLp_coeFn (μ := posRealMeasure) (p := 1)
        (hs := measurableSet_Ioc) (hμs := hμ) (c := (1 : ℂ))).mono fun x hx ↦ by
      dsimp only; rw [hx]; by_cases hxI : x ∈ Set.Ioc (0 : ℝ) t <;> simp [hxI]
  rw [laplaceEval_apply, integral_posReal_eq,
    setIntegral_congr_ae measurableSet_Ioi (ae_imp_of_ae_restrict hae),
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le ht.le]

/-- Uniqueness of the Laplace parameter `z : ℂ`: if `laplaceEval f z₁ = laplaceEval f z₂` for
all `f ∈ L¹((0, ∞))`, then `z₁ = z₂`. -/
theorem eq_of_forall_laplaceEval_eq {z₁ z₂ : ℂ}
    (h : ∀ f : Lp ℂ 1 posRealMeasure, laplaceEval f z₁ = laplaceEval f z₂) : z₁ = z₂ := by
  let F : ℂ → ℝ → ℂ := fun z t ↦ ∫ x in (0 : ℝ)..t, Complex.exp (-z * x)
  have hF_deriv (z : ℂ) (t : ℝ) : HasDerivAt (F z) (Complex.exp (-z * t)) t :=
    intervalIntegral.integral_hasDerivAt_right ((Continuous.intervalIntegrable (by fun_prop) 0 t))
      ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * x)).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * x)).continuousAt
  have hexp_eq (t : ℝ) (ht : 0 < t) : Complex.exp (-z₁ * t) = Complex.exp (-z₂ * t) := by
    have hnhds : F z₁ =ᶠ[𝓝 t] F z₂ := Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      dsimp only [F]; rw [← laplaceEval_indicator_Ioc z₁ hs, ← laplaceEval_indicator_Ioc z₂ hs, h]
    rw [← (hF_deriv z₁ t).deriv, ← (hF_deriv z₂ t).deriv, hnhds.deriv_eq]
  have hratio : (fun t : ℝ ↦ Complex.exp ((z₂ - z₁) * t)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (1 : ℂ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ by
      dsimp only
      rw [show (z₂ - z₁) * (t : ℂ) = -z₁ * t + z₂ * t by ring, Complex.exp_add, hexp_eq t ht,
        ← Complex.exp_add]; simp
  have hc : HasDerivAt (fun t : ℝ ↦ (z₂ - z₁) * (t : ℂ)) ((z₂ - z₁) * 1) 1 :=
    Complex.ofRealCLM.hasDerivAt.const_mul (z₂ - z₁)
  have hderiv_1 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((z₂ - z₁) * t))
      (Complex.exp ((z₂ - z₁) * (1 : ℂ)) * (z₂ - z₁)) (1 : ℝ) := by
    simpa only [Complex.ofReal_one, mul_one] using HasDerivAt.cexp hc
  have hd0 : deriv (fun t : ℝ ↦ Complex.exp ((z₂ - z₁) * t)) 1 = 0 := by
    rw [hratio.deriv_eq, deriv_const]
  rw [hderiv_1.deriv] at hd0
  rcases mul_eq_zero.mp hd0 with hexp0 | hdiff
  · exact absurd hexp0 (Complex.exp_ne_zero _)
  · exact (sub_eq_zero.mp hdiff).symm

/-- For every `z : ℂ`, there exists `f ∈ L¹((0, ∞))` with `laplaceEval f z ≠ 0`. -/
theorem exists_laplaceEval_ne_zero (z : ℂ) :
    ∃ f : Lp ℂ 1 posRealMeasure, laplaceEval f z ≠ 0 := by
  by_contra h; push Not at h
  let F : ℝ → ℂ := fun t ↦ ∫ x in (0 : ℝ)..t, Complex.exp (-z * x)
  have hF0 : F =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (0 : ℂ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ by
      dsimp only [F]; rw [← laplaceEval_indicator_Ioc z ht, h]
  have hderiv : HasDerivAt F (Complex.exp (-z * (1 : ℝ))) 1 :=
    intervalIntegral.integral_hasDerivAt_right ((Continuous.intervalIntegrable (by fun_prop) 0 1))
      ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * x)).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * x)).continuousAt
  have hd0 : deriv F 1 = 0 := by rw [hF0.deriv_eq, deriv_const]
  rw [hderiv.deriv] at hd0; exact Complex.exp_ne_zero _ hd0

/-- As `y → 0⁺`, the Laplace transform of `1_{(0, 1)} ∈ L¹((0, ∞))` converges to `1` rather than
`0` (showing why `C₀([0, ∞), ℂ)` rather than `C₀((0, ∞), ℂ)` is the right codomain). -/
theorem tendsto_nhdsWithin_zero_laplaceEval_indicator_Ioo :
    let hμ : posRealMeasure (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
      rw [posRealMeasure_Ioi_subset Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    let f₀ : Lp ℂ 1 posRealMeasure := indicatorConstLp 1 measurableSet_Ioo hμ (1 : ℂ)
    Tendsto (fun y : ℝ ↦ laplaceEval f₀ y) (𝓝[>] 0) (𝓝 1) := by
  intro hμ f₀
  have h0 : laplaceEval f₀ 0 = 1 := by
    have hae : (fun x : ℝ ↦ Complex.exp (-(0 : ℂ) * x) * (f₀ : ℝ → ℂ) x) =ᵐ[posRealMeasure]
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
      refine (indicatorConstLp_coeFn (μ := posRealMeasure) (p := 1) (hs := measurableSet_Ioo)
        (hμs := hμ) (c := (1 : ℂ))).mono fun x hx ↦ ?_
      dsimp only
      rw [neg_zero, zero_mul, Complex.exp_zero, one_mul, hx]
    rw [laplaceEval_apply, integral_congr_ae hae, integral_indicator measurableSet_Ioo,
      setIntegral_const, Complex.real_smul, mul_one, Measure.real_def,
      posRealMeasure_Ioi_subset Set.Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, Complex.ofReal_one]
  have hcont : ContinuousOn (fun y : ℝ ↦ laplaceEval f₀ y) (Set.Ici 0) :=
    (continuousOn_laplaceEval f₀).comp Complex.continuous_ofReal.continuousOn fun y hy ↦
      show 0 ≤ (y : ℂ).re by simpa only [Complex.ofReal_re] using Set.mem_Ici.mp hy
  have hwa : ContinuousWithinAt (fun y : ℝ ↦ laplaceEval f₀ y) (Set.Ici 0) 0 :=
    hcont 0 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
  rw [← h0]
  exact hwa.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- The Laplace transform of `1_{(0, 1)} ∈ L¹((0, ∞))` does not vanish at infinity on `(0, ∞)`
because `1 / (n + 2) → 0⁺` leaves every compact subset of `(0, ∞)` while `laplaceEval` tends
to `1`. -/
theorem not_tendsto_cocompact_Ioi_laplaceEval_indicator_Ioo :
    let hμ : posRealMeasure (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
      rw [posRealMeasure_Ioi_subset Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    let f₀ : Lp ℂ 1 posRealMeasure := indicatorConstLp 1 measurableSet_Ioo hμ (1 : ℂ)
    ¬ Tendsto (fun y : Set.Ioi (0 : ℝ) ↦ laplaceEval f₀ y.1)
      (cocompact (Set.Ioi (0 : ℝ))) (𝓝 0) := by
  intro hμ f₀ hlim
  let u : ℕ → Set.Ioi (0 : ℝ) :=
    fun n ↦ ⟨1 / ((n : ℝ) + 2), show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity⟩
  have hu_nhds : Tendsto (fun n : ℕ ↦ (u n).1) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (u n).2)
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [u, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hadd
  have hu_cocompact : Tendsto u atTop (cocompact (Set.Ioi (0 : ℝ))) := by
    rw [tendsto_def]
    intro s hs
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
    rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact Eventually.of_forall fun n ↦ hKs (Set.notMem_empty (u n))
    · obtain ⟨m, hm_mem, hm_least⟩ :=
        (hK.image continuous_subtype_val).exists_isLeast ⟨y₀.1, Set.mem_image_of_mem _ hy₀⟩
      obtain ⟨ym, _, rfl⟩ := hm_mem
      have hev : ∀ᶠ n : ℕ in atTop, (u n).1 < ym.1 :=
        (hu_nhds.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds ym.2)
      exact hev.mono fun n hn ↦ hKs fun hmem ↦ hn.not_ge (hm_least (Set.mem_image_of_mem _ hmem))
  have h1 : Tendsto (fun n : ℕ ↦ laplaceEval f₀ (u n).1) atTop (𝓝 1) :=
    (tendsto_nhdsWithin_zero_laplaceEval_indicator_Ioo).comp hu_nhds
  have h0 : Tendsto (fun n : ℕ ↦ laplaceEval f₀ (u n).1) atTop (𝓝 0) :=
    hlim.comp hu_cocompact
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- The real Laplace transform of `f ∈ L¹((0, ∞))` vanishes at infinity along the cocompact filter
on `[0, ∞)`. -/
theorem tendsto_cocompact_laplaceEval (f : Lp ℂ 1 posRealMeasure) :
    Tendsto (fun y : Set.Ici (0 : ℝ) ↦ laplaceEval f y.1)
      (cocompact (Set.Ici (0 : ℝ))) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_laplaceEval_atTop f)) ε hε)
  have hK : IsCompact {y : Set.Ici (0 : ℝ) | y.1 ≤ max M 0} := by
    have hpre : {y : Set.Ici (0 : ℝ) | y.1 ≤ max M 0} =
        ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Icc (0 : ℝ) (max M 0)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
        and_iff_right (Set.mem_Ici.mp y.2)]
    rw [hpre]
    exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  exact Filter.mem_cocompact.mpr ⟨{y : Set.Ici (0 : ℝ) | y.1 ≤ max M 0}, hK, fun y hy ↦
    hM y.1 ((le_max_left M 0).trans (not_le.mp hy).le)⟩

/-- The **Laplace transform** bundled as a continuous linear map
`L¹((0, ∞)) →L[ℂ] C₀([0, ∞), ℂ)`, sending `f` to `y ↦ laplaceEval f y`. -/
noncomputable def laplaceTransform :
    Lp ℂ 1 posRealMeasure →L[ℂ] C₀(Set.Ici (0 : ℝ), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨⟨fun y ↦ laplaceEval f y.1,
          (continuousOn_laplaceEval f).comp_continuous
            (Complex.continuous_ofReal.comp continuous_subtype_val)
            (fun y ↦ show 0 ≤ (y.1 : ℂ).re by
              simpa only [Complex.ofReal_re] using Set.mem_Ici.mp y.2)⟩,
          tendsto_cocompact_laplaceEval f⟩
      map_add' := fun f g ↦ by
        ext y
        change laplaceEval (f + g) y.1 = laplaceEval f y.1 + laplaceEval g y.1
        exact laplaceEval_add f g (by simpa only [Complex.ofReal_re] using Set.mem_Ici.mp y.2)
      map_smul' := fun c f ↦ by
        ext y
        change laplaceEval (c • f) y.1 = c * laplaceEval f y.1
        exact laplaceEval_smul c f y.1 }
    1 fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro y
      change ‖laplaceEval f y.1‖ ≤ ‖f‖
      exact norm_laplaceEval_le f (by simpa only [Complex.ofReal_re] using Set.mem_Ici.mp y.2)

/-- Definitional equality for `laplaceTransform`. -/
theorem laplaceTransform_def (f : Lp ℂ 1 posRealMeasure) :
    laplaceTransform f =
      ⟨⟨fun y : Set.Ici (0 : ℝ) ↦ laplaceEval f y.1,
        (continuousOn_laplaceEval f).comp_continuous
          (Complex.continuous_ofReal.comp continuous_subtype_val)
          (fun y ↦ show 0 ≤ (y.1 : ℂ).re by
            simpa only [Complex.ofReal_re] using Set.mem_Ici.mp y.2)⟩,
        tendsto_cocompact_laplaceEval f⟩ := rfl

/-- Pointwise evaluation of `laplaceTransform`. -/
@[simp, grind =]
theorem laplaceTransform_apply (f : Lp ℂ 1 posRealMeasure) (y : Set.Ici (0 : ℝ)) :
    laplaceTransform f y = laplaceEval f y.1 := rfl

/-- Contraction bound for `laplaceTransform`: `‖laplaceTransform f‖ ≤ ‖f‖`. -/
theorem norm_laplaceTransform_le (f : Lp ℂ 1 posRealMeasure) :
    ‖laplaceTransform f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro y
  change ‖laplaceEval f y.1‖ ≤ ‖f‖
  exact norm_laplaceEval_le f (by simpa only [Complex.ofReal_re] using Set.mem_Ici.mp y.2)

/-- Multiplicativity of `laplaceTransform` on `laplaceConv` (`\eqref{Laplaceconv}`):
`laplaceTransform (laplaceConv f g) = laplaceTransform f * laplaceTransform g`. -/
theorem laplaceTransform_laplaceConv (f g : Lp ℂ 1 posRealMeasure) :
    laplaceTransform (laplaceConv f g) = laplaceTransform f * laplaceTransform g := by
  ext y
  change laplaceEval (laplaceConv f g) y.1 = laplaceEval f y.1 * laplaceEval g y.1
  exact laplaceEval_laplaceConv f g (by simpa only [Complex.ofReal_re] using Set.mem_Ici.mp y.2)

/-- The Laplace transform bundled as a continuous linear map
`L¹((0, ∞)) →L[ℂ] ℓ∞((0, ∞))`. -/
noncomputable def laplaceTransformLpTop :
    Lp ℂ 1 posRealMeasure →L[ℂ] lp (fun _ : Set.Ioi (0 : ℝ) ↦ ℂ) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun y ↦ laplaceEval f y, ⟨‖f‖, by rintro _ ⟨y, rfl⟩; exact norm_laplaceEval_le f y.2.le⟩⟩
      map_add' := fun f g ↦ by ext y; exact laplaceEval_add f g y.2.le
      map_smul' := fun c f ↦ by ext y; exact laplaceEval_smul c f y }
    1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg f) fun y ↦ norm_laplaceEval_le f y.2.le

/-- Definitional equality for `laplaceTransformLpTop`. -/
theorem laplaceTransformLpTop_def (f : Lp ℂ 1 posRealMeasure) :
    laplaceTransformLpTop f = ⟨fun y : Set.Ioi (0 : ℝ) ↦ laplaceEval f y,
      ⟨‖f‖, by rintro _ ⟨y, rfl⟩; exact norm_laplaceEval_le f y.2.le⟩⟩ := rfl

/-- Pointwise evaluation of `laplaceTransformLpTop`. -/
@[simp, grind =]
theorem laplaceTransformLpTop_apply (f : Lp ℂ 1 posRealMeasure) (y : Set.Ioi (0 : ℝ)) :
    laplaceTransformLpTop f y = laplaceEval f y := rfl

/-- Multiplicativity of `laplaceTransformLpTop` on `laplaceConv`. -/
theorem laplaceTransformLpTop_laplaceConv (f g : Lp ℂ 1 posRealMeasure) :
    laplaceTransformLpTop (laplaceConv f g) =
      laplaceTransformLpTop f * laplaceTransformLpTop g := by
  ext y; exact laplaceEval_laplaceConv f g y.2.le

/-- `y ↦ laplaceEval f y` belongs to `L∞((0, ∞))`. -/
theorem memLp_laplaceEval_top (f : Lp ℂ 1 posRealMeasure) :
    MemLp (fun y : ℝ ↦ laplaceEval f y) ∞ posRealMeasure := by
  have hcont : ContinuousOn (fun y : ℝ ↦ laplaceEval f y) (Set.Ioi (0 : ℝ)) :=
    (continuousOn_laplaceEval f).comp Complex.continuous_ofReal.continuousOn fun y hy ↦
      show 0 ≤ (y : ℂ).re by simpa only [Complex.ofReal_re] using le_of_lt hy
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ laplaceEval f y) posRealMeasure := by
    rw [posRealMeasure_def]; exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine memLp_top_of_bound hmeas ‖f‖
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun y hy ↦ norm_laplaceEval_le f hy.le)

/-- The Laplace transform bundled as a continuous linear map
`L¹((0, ∞)) →L[ℂ] L∞((0, ∞))`. -/
noncomputable def laplaceTransformMeasLpTop :
    Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_laplaceEval_top f).toLp (fun y : ℝ ↦ laplaceEval f y)
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [(memLp_laplaceEval_top (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_laplaceEval_top f).toLp _) ((memLp_laplaceEval_top g).toLp _),
          (memLp_laplaceEval_top f).coeFn_toLp, (memLp_laplaceEval_top g).coeFn_toLp,
          (show ∀ᵐ y ∂posRealMeasure, y ∈ Set.Ioi (0 : ℝ) from
            ae_restrict_mem measurableSet_Ioi)] with
          y h1 h2 h3 h4 hy; rw [h1, h2, Pi.add_apply, h3, h4, laplaceEval_add f g hy.le])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(memLp_laplaceEval_top (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_laplaceEval_top f).toLp _),
          (memLp_laplaceEval_top f).coeFn_toLp] with y h1 h2 h3
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
        rw [h1, h2, h3, laplaceEval_smul]) }
    1 fun f ↦ by
      rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine Lp.norm_top_le_of_ae_bound (norm_nonneg f) ?_
      filter_upwards [(memLp_laplaceEval_top f).coeFn_toLp,
        (show ∀ᵐ y ∂posRealMeasure, y ∈ Set.Ioi (0 : ℝ) from
          ae_restrict_mem measurableSet_Ioi)] with y h1 hy
      rw [h1]; exact norm_laplaceEval_le f hy.le

/-- Definitional equality for `laplaceTransformMeasLpTop`. -/
theorem laplaceTransformMeasLpTop_def (f : Lp ℂ 1 posRealMeasure) :
    laplaceTransformMeasLpTop f = (memLp_laplaceEval_top f).toLp (fun y : ℝ ↦ laplaceEval f y) :=
  rfl

/-- Evaluation formula for `laplaceTransformMeasLpTop` as an `L∞` class. -/
theorem laplaceTransformMeasLpTop_apply (f : Lp ℂ 1 posRealMeasure) :
    laplaceTransformMeasLpTop f = (memLp_laplaceEval_top f).toLp (fun y : ℝ ↦ laplaceEval f y) :=
  laplaceTransformMeasLpTop_def f

/-- Almost-everywhere evaluation formula for `laplaceTransformMeasLpTop`. -/
theorem laplaceTransformMeasLpTop_ae_eq (f : Lp ℂ 1 posRealMeasure) :
    ∀ᵐ y ∂posRealMeasure, laplaceTransformMeasLpTop f y = laplaceEval f y := by
  rw [laplaceTransformMeasLpTop_apply]; exact (memLp_laplaceEval_top f).coeFn_toLp

/-- Multiplicativity of `laplaceTransformMeasLpTop` on `laplaceConv`. -/
theorem laplaceTransformMeasLpTop_laplaceConv (f g : Lp ℂ 1 posRealMeasure) :
    laplaceTransformMeasLpTop (laplaceConv f g) =
      laplaceTransformMeasLpTop f * laplaceTransformMeasLpTop g := Lp.ext (by
  filter_upwards [laplaceTransformMeasLpTop_ae_eq (laplaceConv f g),
    Lp.coeFn_mul (laplaceTransformMeasLpTop f) (laplaceTransformMeasLpTop g),
    laplaceTransformMeasLpTop_ae_eq f, laplaceTransformMeasLpTop_ae_eq g,
    (show ∀ᵐ y ∂posRealMeasure, y ∈ Set.Ioi (0 : ℝ) from
      ae_restrict_mem measurableSet_Ioi)] with y h1 hmul h2 h3 hy
  rw [h1, hmul, Pi.mul_apply, h2, h3, laplaceEval_laplaceConv f g hy.le])

end LaplaceTransform

end Papers.arxiv_2208_09654

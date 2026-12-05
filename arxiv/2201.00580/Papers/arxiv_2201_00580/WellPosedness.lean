module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00580.Forcing
public import Papers.arxiv_2201_00580.PazyClassical
public import Papers.arxiv_2201_00580.Semigroup

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Mild and Classical Well-Posedness for the Dynamic Wave System

Instantiates `BoundaryControlOperator` on the dynamic wave group `(e^{t𝒜})_{t ∈ ℝ}`, defines
mild and second-order classical solutions of system `\eqref{eq1to4}`, establishes mild
well-posedness and `C([0, T]; ℍ¹) ∩ C¹([0, T]; 𝕃²)` regularity for arbitrary forcing
`(F, G) ∈ 𝕃²_T` (Section 2, Proposition (b)), and proves the repaired classical well-posedness
theorem in `C¹([0, T]; ℍ¹) ∩ C([0, T]; ℍ²) ∩ C²([0, T]; 𝕃²)` for `C¹([0, T]; 𝕃²)` forcing
and `Y₀ ∈ ℍ² × ℍ¹` (Section 2, Proposition (a)).

## Main declarations

* `Papers.arxiv_2201_00580.waveBCO`: `BoundaryControlOperator` instance for the wave group.
* `Papers.arxiv_2201_00580.waveMildState`,
  `Papers.arxiv_2201_00580.IsWaveMildSolution`,
  `Papers.arxiv_2201_00580.existsUnique_waveMildSolution`: mild well-posedness and
  `C([0, T]; ℍ¹) ∩ C¹([0, T]; 𝕃²)` regularity for all `W ∈ 𝕃²_T` and `Y₀ ∈ ℋ_{en}`.
* `Papers.arxiv_2201_00580.IsWaveClassicalSolution`,
  `Papers.arxiv_2201_00580.existsUnique_waveClassicalSolution_of_c1`: repaired Section 2
  Proposition (a) for `Y₀ ∈ ℍ² × ℍ¹` and `f₂ ∈ C¹([0, T]; 𝕃²)`.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec2`, L112–L132):
  system `\eqref{eq1to4}`, abstract Cauchy problem `(ACP)`, and Proposition (a)–(b).

## Formalization Notes

* Section 2 Proposition (a) (`L126–L132`) claims classical regularity `C¹([0,T];ℍ¹) ∩
  C([0,T];ℍ²)` and `C²([0,T];𝕃²)` for arbitrary `(F, G) ∈ 𝕃²_T`; this requires `C¹([0, T]; 𝕃²)`
  forcing (verified counterexample in `ErrataCounterexamples.lean`). Proposition (a)–(b) also writes
  `Y` instead of the displacement `y` for the regularity spaces.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_00580

open TauCeti TauCeti.Semigroups SemigroupTheory

/-- Continuous linear embedding `v ↦ (0, v) ∈ ℋ_{en}`. -/
def sndHEnL {l : ℝ} (hl : 0 < l) : L2Space l →L[ℝ] HEn hl :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ mkHEn 0 v
      map_add' := fun v₁ v₂ ↦ by apply hEn_ext <;> simp
      map_smul' := fun c v ↦ by apply hEn_ext <;> simp }
    1 fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), hEn_norm_sq_eq, hEnFst_mkHEn, hEnSnd_mkHEn,
        norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]

@[simp]
theorem sndHEnL_apply {l : ℝ} (hl : 0 < l) (v : L2Space l) :
    sndHEnL hl v = mkHEn 0 v := by
  rw [sndHEnL, LinearMap.mkContinuous_apply]
  rfl

/-- `BoundaryControlOperator` packaging the dynamic wave group `(e^{t𝒜})_{t ∈ ℝ}` on `ℋ_{en}`. -/
def waveBCO {l : ℝ} (hl : 0 < l) : BoundaryControlOperator (HEn hl) (Fin 0 → ℝ) :=
  zeroControlBCO ((waveGroup hl).toSemigroup)

@[simp]
theorem waveBCO_S {l : ℝ} (hl : 0 < l) : (waveBCO hl).S = (waveGroup hl).toSemigroup :=
  zeroControlBCO_S _

@[simp]
theorem waveBCO_Amax {l : ℝ} (hl : 0 < l) : (waveBCO hl).Amax = aOp hl := by
  rw [waveBCO, zeroControlBCO_Amax, ← StronglyContinuousGroup.generator_def, waveGroup_generator]

@[simp]
theorem waveBCO_D₀ {l : ℝ} (hl : 0 < l) : (waveBCO hl).D₀ = 0 :=
  zeroControlBCO_D₀ _

@[simp]
theorem waveBCO_opD₀ {l : ℝ} (hl : 0 < l) : (waveBCO hl).opD₀ = 0 :=
  zeroControlBCO_opD₀ _

/-- Duhamel state curve `t ↦ e^{t𝒜} Y₀ + ∫₀ᵗ e^{(t - s)𝒜} f(s) ds ∈ ℋ_{en}`. -/
def waveMildState {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (f : ℝ → HEn hl) (t : ℝ) : HEn hl :=
  (waveGroup hl).toSemigroup.duhamel f Y₀ t

theorem waveMildState_eq_bivpMildSolution {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (f : ℝ → HEn hl)
    (t : ℝ) : waveMildState hl Y₀ f t = (waveBCO hl).bivpMildSolution f 0 0 Y₀ t :=
  (bco_bivpMildSolution_eq_duhamel ((waveGroup hl).toSemigroup) f Y₀ t).symm

@[simp]
theorem waveMildState_zero_right {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (f : ℝ → HEn hl) :
    waveMildState hl Y₀ f 0 = Y₀ :=
  (waveGroup hl).toSemigroup.duhamel_zero_right f Y₀

theorem waveMildState_zero_zero {l : ℝ} (hl : 0 < l) (t : ℝ) :
    waveMildState hl 0 0 t = 0 :=
  (waveGroup hl).toSemigroup.duhamel_zero_zero t

theorem waveMildState_smul {l : ℝ} (hl : 0 < l) (c : ℝ) (Y₀ : HEn hl) (f : ℝ → HEn hl)
    (t : ℝ) : waveMildState hl (c • Y₀) (c • f) t = c • waveMildState hl Y₀ f t :=
  (waveGroup hl).toSemigroup.duhamel_smul c f Y₀ t

theorem waveMildState_neg {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (f : ℝ → HEn hl) (t : ℝ) :
    waveMildState hl (-Y₀) (-f) t = -waveMildState hl Y₀ f t :=
  (waveGroup hl).toSemigroup.duhamel_neg f Y₀ t

theorem waveMildState_add {T l : ℝ} (hl : 0 < l) {Y₀₁ Y₀₂ : HEn hl} {f₁ f₂ : ℝ → HEn hl}
    (hf₁ : IntegrableOn f₁ (Ioc 0 T) volume) (hf₂ : IntegrableOn f₂ (Ioc 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    waveMildState hl (Y₀₁ + Y₀₂) (f₁ + f₂) t =
      waveMildState hl Y₀₁ f₁ t + waveMildState hl Y₀₂ f₂ t := by
  have h1 : IntegrableOn (fun s ↦ f₁ s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s) +
      (waveBCO hl).opD₀ ((0 : ℝ → Fin 0 → ℝ) s)) (Ioc 0 T) volume := by
    simpa [waveBCO_D₀, waveBCO_opD₀] using hf₁
  have h2 : IntegrableOn (fun s ↦ f₂ s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s) +
      (waveBCO hl).opD₀ ((0 : ℝ → Fin 0 → ℝ) s)) (Ioc 0 T) volume := by
    simpa [waveBCO_D₀, waveBCO_opD₀] using hf₂
  simpa only [waveMildState_eq_bivpMildSolution, zero_add] using
    (waveBCO hl).bivpMildSolution_add h1 h2 Y₀₁ Y₀₂ ht

theorem waveMildState_sub {T l : ℝ} (hl : 0 < l) {Y₀₁ Y₀₂ : HEn hl} {f₁ f₂ : ℝ → HEn hl}
    (hf₁ : IntegrableOn f₁ (Ioc 0 T) volume) (hf₂ : IntegrableOn f₂ (Ioc 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    waveMildState hl (Y₀₁ - Y₀₂) (f₁ - f₂) t =
      waveMildState hl Y₀₁ f₁ t - waveMildState hl Y₀₂ f₂ t := by
  have h1 : IntegrableOn (fun s ↦ f₁ s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s) +
      (waveBCO hl).opD₀ ((0 : ℝ → Fin 0 → ℝ) s)) (Ioc 0 T) volume := by
    simpa [waveBCO_D₀, waveBCO_opD₀] using hf₁
  have h2 : IntegrableOn (fun s ↦ f₂ s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s) +
      (waveBCO hl).opD₀ ((0 : ℝ → Fin 0 → ℝ) s)) (Ioc 0 T) volume := by
    simpa [waveBCO_D₀, waveBCO_opD₀] using hf₂
  simpa only [waveMildState_eq_bivpMildSolution, sub_self] using
    (waveBCO hl).bivpMildSolution_sub h1 h2 Y₀₁ Y₀₂ ht

theorem waveMildState_congr_ae {T l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) {f₁ f₂ : ℝ → HEn hl}
    (hae : f₁ =ᵐ[volume.restrict (Ioo 0 T)] f₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    waveMildState hl Y₀ f₁ t = waveMildState hl Y₀ f₂ t := by
  rw [waveMildState, StronglyContinuousSemigroup.duhamel_apply,
    waveMildState, StronglyContinuousSemigroup.duhamel_apply]
  congr 1
  have hae_oc : f₁ =ᵐ[volume.restrict (Ioc 0 T)] f₂ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae_t : f₁ =ᵐ[volume.restrict (Ioc 0 t)] f₂ :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hae_oc
  refine integral_congr_ae ?_
  filter_upwards [hae_t] with s hs
  rw [hs]

theorem continuousOn_waveMildState {T l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) {f : ℝ → HEn hl}
    (hf : IntegrableOn f (Ioc 0 T) volume) : ContinuousOn (waveMildState hl Y₀ f) (Icc 0 T) := by
  have heq : EqOn (waveMildState hl Y₀ f) (fun t ↦ (waveGroup hl).toSemigroup.realOperator t Y₀ +
      ∫ s in Ioc 0 t, (waveGroup hl).toSemigroup.realOperator (t - s) (f s)) (Icc 0 T) :=
    fun t _ ↦ (waveGroup hl).toSemigroup.duhamel_apply f Y₀ t
  exact ((waveGroup hl).toSemigroup.continuousOn_duhamel_of_integrableOn hf Y₀).congr heq

theorem norm_waveMildState_le {T l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (W : L2TSpace T l)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖waveMildState hl Y₀ (forceHEn hl W) t‖ ≤
      Real.exp t * ‖Y₀‖ + Real.exp t * Real.sqrt T * ‖W‖ := by
  rw [waveMildState, StronglyContinuousSemigroup.duhamel_apply]
  have h1 : ‖(waveGroup hl).toSemigroup.realOperator t Y₀‖ ≤ Real.exp t * ‖Y₀‖ := by
    rw [(waveGroup hl).toSemigroup_realOperator_of_nonneg ht.1]
    refine ((waveGroup hl t).le_opNorm Y₀).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa [abs_of_nonneg ht.1] using norm_waveGroup_le hl t
  have hi_force := integrableOn_Ioc_forceHEn (T := T) hl W
  have hi_op := (waveGroup hl).toSemigroup.integrableOn_realOperator_sub hi_force ht
  have hbd : ∀ s ∈ Ioc 0 t, ‖(waveGroup hl).toSemigroup.realOperator (t - s) (forceHEn hl W s)‖ ≤
      Real.exp t * ‖forceHEn hl W s‖ := fun s hs ↦ by
    rw [(waveGroup hl).toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hs.2)]
    refine ((waveGroup hl (t - s)).le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hle : |t - s| ≤ t := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      linarith [hs.1]
    exact (norm_waveGroup_le hl (t - s)).trans (Real.exp_le_exp.mpr hle)
  have hi_rhs : IntegrableOn (fun s ↦ Real.exp t * ‖forceHEn hl W s‖) (Ioc 0 t) volume :=
    (hi_force.mono_set (Ioc_subset_Ioc_right ht.2)).norm.const_mul _
  have h2 : ‖∫ s in Ioc 0 t, (waveGroup hl).toSemigroup.realOperator (t - s) (forceHEn hl W s)‖ ≤
      Real.exp t * Real.sqrt T * ‖W‖ := by
    calc ‖∫ s in Ioc 0 t, (waveGroup hl).toSemigroup.realOperator (t - s) (forceHEn hl W s)‖
        ≤ ∫ s in Ioc 0 t, ‖(waveGroup hl).toSemigroup.realOperator (t - s) (forceHEn hl W s)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t, Real.exp t * ‖forceHEn hl W s‖ :=
          setIntegral_mono_on hi_op.norm hi_rhs measurableSet_Ioc hbd
      _ = Real.exp t * ∫ s in Ioc 0 t, ‖forceHEn hl W s‖ := integral_const_mul _ _
      _ ≤ Real.exp t * ∫ s in Ioc 0 T, ‖forceHEn hl W s‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos t).le
          exact setIntegral_mono_set hi_force.norm
            (Filter.Eventually.of_forall fun s ↦ norm_nonneg _)
            (Eventually.of_forall fun s hs ↦ Ioc_subset_Ioc_right ht.2 hs)
      _ ≤ Real.exp t * (Real.sqrt T * ‖W‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_forceHEn_le (ht.1.trans ht.2) hl W)
            (Real.exp_pos t).le
      _ = Real.exp t * Real.sqrt T * ‖W‖ := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- For `U ∈ D(𝒜)`, the first component of `𝒜 U` embedded into `𝕃²` equals `hEnSnd U`. -/
theorem h1ToL2L_hEnFst_aOp {l : ℝ} (hl : 0 < l) {U : HEn hl} (hU : U ∈ (aOp hl).domain) :
    h1ToL2L hl (hEnFst (aOp hl ⟨U, hU⟩)) = hEnSnd U := by
  have hUdom : U ∈ aDomain hl := (aOp_domain hl) ▸ hU
  obtain ⟨u, v, hUv⟩ := (mem_aDomain_iff U).1 hUdom
  have hsub : (⟨U, hU⟩ : (aOp hl).domain) =
      ⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v), hUv ▸ hU⟩ := Subtype.ext hUv
  rw [hsub, aOp_apply_mk hl u v, hEnFst_mkHEn, hUv, hEnSnd_mkHEn]

/-- Faithful mild solution predicate for system `\eqref{eq1to4}` on `[0, T]` with forcing
`(F, G) ∈ 𝕃²_T` and initial state `Y₀ ∈ ℋ_{en}` (`y ∈ C([0, T]; ℍ¹) ∩ C¹([0, T]; 𝕃²)`). -/
def IsWaveMildSolution (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (W : L2TSpace T l)
    (Y : ℝ → HEn hl) : Prop :=
  ContinuousOn Y (Icc 0 T) ∧ Y 0 = Y₀ ∧
    (∀ t ∈ Icc 0 T,
      ∃ hξt : (∫ s in Ioc 0 t, Y s) ∈ aDomain hl,
        aOp hl ⟨∫ s in Ioc 0 t, Y s, (aOp_domain hl).symm ▸ hξt⟩ =
          Y t - Y₀ - ∫ s in Ioc 0 t, forceHEn hl W s) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ h1ToL2L hl (hEnFst (Y s))) (hEnSnd (Y t)) (Icc 0 T) t)

theorem isWaveMildSolution_iff (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (W : L2TSpace T l)
    (Y : ℝ → HEn hl) :
    IsWaveMildSolution T hl Y₀ W Y ↔
      ContinuousOn Y (Icc 0 T) ∧ Y 0 = Y₀ ∧
        (∀ t ∈ Icc 0 T,
          ∃ hξt : (∫ s in Ioc 0 t, Y s) ∈ aDomain hl,
            aOp hl ⟨∫ s in Ioc 0 t, Y s, (aOp_domain hl).symm ▸ hξt⟩ =
              Y t - Y₀ - ∫ s in Ioc 0 t, forceHEn hl W s) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt (fun s ↦ h1ToL2L hl (hEnFst (Y s))) (hEnSnd (Y t)) (Icc 0 T) t) := by
  rw [IsWaveMildSolution]

/-- **Section 2, Proposition (b)**: for every `(F, G) ∈ 𝕃²_T` and `Y₀ ∈ ℋ_{en}`, there exists a
unique mild solution `Y` to `\eqref{eq1to4}` satisfying `y ∈ C([0, T]; ℍ¹) ∩ C¹([0, T]; 𝕃²)`. -/
theorem existsUnique_waveMildSolution {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (Y₀ : HEn hl) (W : L2TSpace T l) :
    IsWaveMildSolution T hl Y₀ W (waveMildState hl Y₀ (forceHEn hl W)) ∧
      ∀ Y : ℝ → HEn hl, IsWaveMildSolution T hl Y₀ W Y →
        EqOn Y (waveMildState hl Y₀ (forceHEn hl W)) (Icc 0 T) := by
  let f : ℝ → HEn hl := forceHEn hl W
  have hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)) := memLp_forceHEn hl W
  have hf_int : IntegrableOn f (Ioc 0 T) volume := integrableOn_Ioc_forceHEn hl W
  have hzb : IsW1pInterval 2 T (0 : ℝ → Fin 0 → ℝ) 0 := by
    rw [isW1pInterval_iff]
    refine ⟨continuousOn_const, MemLp.zero, MemLp.zero, ?_⟩
    exact hasWeakLineDerivOn_of_hasLineDerivAt locallyIntegrableOn_zero locallyIntegrableOn_zero
      fun t _ ↦ by
        convert (hasDerivAt_const t (0 : Fin 0 → ℝ)).hasFDerivAt.hasLineDerivAt 1
  obtain ⟨hcont_bco, hmild_bco, huniq_bco⟩ := (waveBCO hl).wellPosed hT one_le_two hf_mem hzb Y₀
  have h_eq : ∀ t, waveMildState hl Y₀ f t = (waveBCO hl).bivpMildSolution f 0 0 Y₀ t :=
    fun t ↦ waveMildState_eq_bivpMildSolution hl Y₀ f t
  have hmild : IsBIVPMildSolution (waveBCO hl) T f 0 0 Y₀ (waveMildState hl Y₀ f) :=
    hmild_bco.congr hT fun t _ ↦ (h_eq t).symm
  have hY_cont : ContinuousOn (waveMildState hl Y₀ f) (Icc 0 T) :=
    hcont_bco.congr fun t _ ↦ h_eq t
  let Y := waveMildState hl Y₀ f
  have hY_cont' : ContinuousOn Y (Icc 0 T) := hY_cont
  have hgen : (waveGroup hl).toSemigroup.generator = aOp hl := by
    rw [← StronglyContinuousGroup.generator_def, waveGroup_generator hl]
  have hGenS : (waveBCO hl).S.generator = aOp hl :=
    (congrArg StronglyContinuousSemigroup.generator (waveBCO_S hl)).trans hgen
  have h_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ h1ToL2L hl (hEnFst (Y s))) (hEnSnd (Y t)) (Icc 0 T) t := by
    intro t ht
    let L : HEn hl →L[ℝ] L2Space l := (h1ToL2L hl).comp (hEnFstL hl)
    have hL_f : ∀ s, L (f s) = 0 := fun s ↦ by simp [L, f]
    have hId : ∀ r ∈ Icc 0 T,
        h1ToL2L hl (hEnFst (Y r)) = h1ToL2L hl (hEnFst Y₀) + ∫ s in (0 : ℝ)..r, hEnSnd (Y s) :=
      fun r hr ↦ by
        have hξr_b := hmild.integral_mem_domain hr
        simp only [waveBCO_S, waveBCO_D₀, Pi.zero_apply, zero_apply,
          sub_zero, hgen, aOp_domain] at hξr_b
        have hξr : (∫ s in Ioc 0 r, Y s) ∈ (aOp hl).domain := (aOp_domain hl).symm ▸ hξr_b
        have hmap := hmild.map_integral_eq hr
        have hAp : L (aOp hl ⟨∫ s in Ioc 0 r, Y s, hξr⟩) =
            L (Y r - Y₀ - ∫ s in Ioc 0 r, f s) := by
          refine congrArg L ?_
          have hlhs : aOp hl ⟨∫ s in Ioc 0 r, Y s, hξr⟩ =
              (waveBCO hl).S.generator
                ⟨∫ s in Ioc 0 r,
                  (waveMildState hl Y₀ f s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s)),
                  hmild.integral_mem_domain hr⟩ :=
            linearPMap_congr_apply hGenS.symm hξr (hmild.integral_mem_domain hr)
              (by simp [Y, waveBCO_D₀])
          refine hlhs.trans ?_
          simpa only [waveBCO_D₀, waveBCO_opD₀, Pi.zero_apply, zero_apply,
            sub_zero, add_zero] using hmap
        have hLH : L (aOp hl ⟨∫ s in Ioc 0 r, Y s, hξr⟩) = ∫ s in Ioc 0 r, hEnSnd (Y s) := by
          dsimp only [L]
          rw [ContinuousLinearMap.comp_apply, hEnFstL_apply, h1ToL2L_hEnFst_aOp hl hξr]
          have hYr : IntegrableOn Y (Ioc 0 r) volume :=
            (hY_cont'.integrableOn_compact isCompact_Icc).mono_set
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2))
          simpa [hEnSndL_apply] using
            (ContinuousLinearMap.integral_comp_comm (hEnSndL hl) hYr).symm
        have hLf_int : L (∫ s in Ioc 0 r, f s) = 0 := by
          have hfr : IntegrableOn f (Ioc 0 r) volume := hf_int.mono_set (Ioc_subset_Ioc_right hr.2)
          rw [← ContinuousLinearMap.integral_comp_comm L hfr]
          simp [hL_f]
        rw [hLH, map_sub, map_sub, hLf_int, sub_zero, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, hEnFstL_apply, hEnFstL_apply] at hAp
        rw [intervalIntegral.integral_of_le hr.1]
        exact eq_add_of_sub_eq' hAp.symm
    have hSnd_cont : ContinuousOn (fun s ↦ hEnSnd (Y s)) (Icc 0 T) :=
      ((hEnSndL hl).continuous.comp_continuousOn hY_cont').congr fun s _ ↦
        (hEnSndL_apply hl (Y s)).symm
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hftc : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, hEnSnd (Y s))
        (hEnSnd (Y t)) (Icc 0 T) t :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hSnd_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
        (hSnd_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hSnd_cont t ht)
    exact (hftc.const_add (h1ToL2L hl (hEnFst Y₀))).congr (fun r hr ↦ hId r hr) (hId t ht)
  refine ⟨⟨hY_cont, waveMildState_zero_right hl Y₀ f, fun t ht ↦ ?_, h_deriv⟩, fun Z hZ ↦ ?_⟩
  · have hξ : (∫ s in Ioc 0 t, Y s) ∈ aDomain hl := by
      have := hmild.integral_mem_domain ht
      simpa [waveBCO_S, waveBCO_D₀, hgen, aOp_domain] using this
    refine ⟨hξ, ?_⟩
    have hmap := hmild.map_integral_eq ht
    have hlhs : aOp hl ⟨∫ s in Ioc 0 t, Y s, (aOp_domain hl).symm ▸ hξ⟩ =
        (waveBCO hl).S.generator
          ⟨∫ s in Ioc 0 t,
            (waveMildState hl Y₀ f s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s)),
            hmild.integral_mem_domain ht⟩ :=
      linearPMap_congr_apply hGenS.symm ((aOp_domain hl).symm ▸ hξ)
        (hmild.integral_mem_domain ht) (by simp [Y, waveBCO_D₀])
    refine hlhs.trans ?_
    simpa only [waveBCO_D₀, waveBCO_opD₀, Pi.zero_apply, zero_apply,
      sub_zero, add_zero] using hmap
  · have hZ_bco : IsBIVPMildSolution (waveBCO hl) T f 0 0 Y₀ Z := by
      rw [isBIVPMildSolution_iff]
      refine ⟨hZ.1, continuousOn_const, by simpa [waveBCO_D₀, waveBCO_opD₀] using hf_int,
        hZ.2.1, fun t ht ↦ ?_⟩
      obtain ⟨hξ, hmap⟩ := hZ.2.2.1 t ht
      have hξb : (∫ s in Ioc 0 t, (Z s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s))) ∈
          (waveBCO hl).S.generator.domain := by
        rw [congrArg LinearPMap.domain hGenS, aOp_domain]
        simpa [waveBCO_D₀] using hξ
      refine ⟨hξb, ?_⟩
      have hAp : (waveBCO hl).S.generator
          ⟨∫ s in Ioc 0 t, (Z s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s)), hξb⟩ =
          aOp hl ⟨∫ s in Ioc 0 t, Z s, (aOp_domain hl).symm ▸ hξ⟩ :=
        linearPMap_congr_apply hGenS hξb ((aOp_domain hl).symm ▸ hξ) (by simp [waveBCO_D₀])
      simpa [waveBCO_D₀, waveBCO_opD₀] using hAp.trans hmap
    intro t ht
    exact (huniq_bco Z hZ_bco ht).trans (h_eq t).symm

/-- Faithful second-order classical solution predicate for system `\eqref{eq1to4}` on `[0, T]`:
`y ∈ C([0, T]; ℍ²) ∩ C¹([0, T]; ℍ¹) ∩ C²([0, T]; 𝕃²)` satisfying `y'' = ℬ y + f₂` and initial
data `Y₀ ∈ ℍ² × ℍ¹`. -/
def IsWaveClassicalSolution (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (f₂ : ℝ → L2Space l)
    (y : ℝ → H1Space hl) (y₂ : ℝ → H2Space hl) : Prop :=
  y 0 = hEnFst Y₀ ∧ ContinuousOn y₂ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, h2ToH1L hl (y₂ t) = y t) ∧
    ∃ y' : ℝ → H1Space hl, ContinuousOn y' (Icc 0 T) ∧ h1ToL2L hl (y' 0) = hEnSnd Y₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t) ∧
      ∃ y'' : ℝ → L2Space l, ContinuousOn y'' (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ h1ToL2L hl (y' s)) (y'' t) (Icc 0 T) t ∧
          y'' t = bOp hl (y₂ t) + f₂ t

theorem isWaveClassicalSolution_iff (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (f₂ : ℝ → L2Space l) (y : ℝ → H1Space hl) (y₂ : ℝ → H2Space hl) :
    IsWaveClassicalSolution T hl Y₀ f₂ y y₂ ↔
      y 0 = hEnFst Y₀ ∧ ContinuousOn y₂ (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, h2ToH1L hl (y₂ t) = y t) ∧
        ∃ y' : ℝ → H1Space hl, ContinuousOn y' (Icc 0 T) ∧ h1ToL2L hl (y' 0) = hEnSnd Y₀ ∧
          (∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t) ∧
          ∃ y'' : ℝ → L2Space l, ContinuousOn y'' (Icc 0 T) ∧
            ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ h1ToL2L hl (y' s)) (y'' t) (Icc 0 T) t ∧
              y'' t = bOp hl (y₂ t) + f₂ t := by
  rw [IsWaveClassicalSolution]

private def mkHEnL {l : ℝ} (hl : 0 < l) : H1Space hl × L2Space l →L[ℝ] HEn hl :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ mkHEn p.1 p.2
      map_add' := fun p₁ p₂ ↦ by apply hEn_ext <;> simp
      map_smul' := fun c p ↦ by apply hEn_ext <;> simp }
    2 fun p ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Real.sqrt_sq (norm_nonneg _), hEn_norm_sq_eq, hEnFst_mkHEn, hEnSnd_mkHEn,
        Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have h2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
      nlinarith [norm_nonneg p.1, norm_nonneg p.2, sq_nonneg (‖p.1‖ - ‖p‖), sq_nonneg (‖p.2‖ - ‖p‖)]

private lemma mkHEnL_apply {l : ℝ} (hl : 0 < l) (p : H1Space hl × L2Space l) :
    mkHEnL hl p = mkHEn p.1 p.2 := by
  rw [mkHEnL, LinearMap.mkContinuous_apply]
  rfl

/-- Any classical solution with `L¹` forcing `f₂` coincides with `waveMildState` on `[0, T]`. -/
theorem IsWaveClassicalSolution.eq_waveMildState {T l : ℝ} (hl : 0 < l)
    {Y₀ : HEn hl} {f₂ : ℝ → L2Space l} (hf₂ : IntegrableOn f₂ (Ioc 0 T) volume)
    {y : ℝ → H1Space hl} {y₂ : ℝ → H2Space hl}
    (hcl : IsWaveClassicalSolution T hl Y₀ f₂ y y₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = hEnFst (waveMildState hl Y₀ (fun s ↦ mkHEn 0 (f₂ s)) t) := by
  obtain ⟨hy0, _, hy₂_eq, y', hy'_cont, hy'0, hy'_deriv, y'', hy''_cont, hy''_deriv⟩ := hcl
  let Y : ℝ → HEn hl := fun s ↦ mkHEnL hl (y s, h1ToL2L hl (y' s))
  let Y' : ℝ → HEn hl := fun s ↦ mkHEnL hl (y' s, y'' s)
  have hY_mk : ∀ s, Y s = mkHEn (y s) (h1ToL2L hl (y' s)) := fun s ↦ mkHEnL_apply hl _
  have hY'_mk : ∀ s, Y' s = mkHEn (y' s) (y'' s) := fun s ↦ mkHEnL_apply hl _
  have hY0 : Y 0 = Y₀ := by
    apply hEn_ext
    · rw [hY_mk 0, hEnFst_mkHEn, hy0]
    · rw [hY_mk 0, hEnSnd_mkHEn, hy'0]
  have hY'_cont : ContinuousOn Y' (Icc 0 T) :=
    (mkHEnL hl).continuous.comp_continuousOn (hy'_cont.prodMk hy''_cont)
  have hY_class : IsInhomogeneousClassicalSolutionOn (waveGroup hl).toSemigroup.generator T
      (fun s ↦ sndHEnL hl (f₂ s)) Y₀ Y := by
    rw [isInhomogeneousClassicalSolutionOn_iff]
    refine ⟨hY0, Y', hY'_cont, fun s hs ↦ ?_⟩
    have hY_mem : Y s ∈ aDomain hl := by
      have heq : Y s = mkHEn (h2ToH1L hl (y₂ s)) (h1ToL2L hl (y' s)) := by
        rw [hY_mk s, hy₂_eq s hs]
      rw [heq]
      exact mkHEn_mem_aDomain hl (y₂ s) (y' s)
    have hgen : (waveGroup hl).toSemigroup.generator = aOp hl := by
      rw [← StronglyContinuousGroup.generator_def, waveGroup_generator hl]
    have hYs_dom : Y s ∈ (waveGroup hl).toSemigroup.generator.domain := by
      rw [hgen, aOp_domain hl]
      exact hY_mem
    have hY_d : HasDerivWithinAt Y (Y' s) (Icc 0 T) s := by
      have hpair : HasDerivWithinAt (fun r ↦ (y r, h1ToL2L hl (y' r))) (y' s, y'' s) (Icc 0 T) s :=
        (hy'_deriv s hs).prodMk (hy''_deriv s hs).1
      exact (mkHEnL hl).hasFDerivAt.comp_hasDerivWithinAt s hpair
    refine ⟨hYs_dom, hY_d, ?_⟩
    have hAp : (waveGroup hl).toSemigroup.generator ⟨Y s, hYs_dom⟩ =
        mkHEn (y' s) (bOp hl (y₂ s)) := by
      have heq : (waveGroup hl).toSemigroup.generator ⟨Y s, hYs_dom⟩ =
          aOp hl ⟨mkHEn (h2ToH1L hl (y₂ s)) (h1ToL2L hl (y' s)),
            (aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl (y₂ s) (y' s)⟩ :=
        linearPMap_congr_apply hgen hYs_dom
          ((aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl (y₂ s) (y' s))
          (by rw [hY_mk s, hy₂_eq s hs])
      exact heq.trans (aOp_apply_mk hl (y₂ s) (y' s) _)
    rw [hAp, hY'_mk s, (hy''_deriv s hs).2, sndHEnL_apply]
    apply hEn_ext <;> simp
  have hf_int : IntegrableOn (fun s ↦ sndHEnL hl (f₂ s)) (Ioc 0 T) volume :=
    (sndHEnL hl).integrable_comp hf₂
  have heq := hY_class.eq_duhamel_of_integrableOn hf_int ht
  rw [← StronglyContinuousSemigroup.duhamel_apply] at heq
  have heq' : Y t = waveMildState hl Y₀ (fun s ↦ mkHEn 0 (f₂ s)) t := by
    rw [waveMildState]
    simpa only [sndHEnL_apply] using heq
  rw [← hEnFst_mkHEn (y t) (h1ToL2L hl (y' t)), ← hY_mk t]
  exact congrArg hEnFst heq'

/-- **Section 2, Proposition (a) (repaired)**: for `Y₀ ∈ ℍ² × ℍ¹` (`Y₀ ∈ aDomain hl`) and
`C¹([0, T]; 𝕃²)` forcing `f₂`, there exists a unique classical solution `(y, y₂)` on `[0, T]`
belonging to `C¹([0, T]; ℍ¹) ∩ C([0, T]; ℍ²) ∩ C²([0, T]; 𝕃²)`. -/
theorem existsUnique_waveClassicalSolution_of_c1 {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {Y₀ : HEn hl} (hY₀ : Y₀ ∈ aDomain hl) {f₂ f₂' : ℝ → L2Space l}
    (hf₂' : ContinuousOn f₂' (Icc 0 T))
    (hf₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt f₂ (f₂' t) (Icc 0 T) t) :
    ∃ y : ℝ → H1Space hl, ∃ y₂ : ℝ → H2Space hl,
      IsWaveClassicalSolution T hl Y₀ f₂ y y₂ ∧
      ∀ z : ℝ → H1Space hl, ∀ z₂ : ℝ → H2Space hl,
        IsWaveClassicalSolution T hl Y₀ f₂ z z₂ →
        EqOn z y (Icc 0 T) ∧ EqOn z₂ y₂ (Icc 0 T) := by
  let g : ℝ → HEn hl := fun s ↦ sndHEnL hl (f₂ s)
  let g' : ℝ → HEn hl := fun s ↦ sndHEnL hl (f₂' s)
  have hg'_cont : ContinuousOn g' (Icc 0 T) := (sndHEnL hl).continuous.comp_continuousOn hf₂'
  have hg_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t := fun t ht ↦
    (sndHEnL hl).hasFDerivAt.comp_hasDerivWithinAt t (hf₂ t ht)
  have hY₀_dom : Y₀ ∈ (waveGroup hl).toSemigroup.domain := by
    rw [← (waveGroup hl).toSemigroup.generator_domain, ← StronglyContinuousGroup.generator_def,
      waveGroup_generator hl, aOp_domain hl]
    exact hY₀
  have hcl_acp := duhamel_isInhomogeneousClassicalSolutionOn_of_c1
    ((waveGroup hl).toSemigroup) hT hg'_cont hg_deriv hY₀_dom
  rw [isInhomogeneousClassicalSolutionOn_iff] at hcl_acp
  obtain ⟨hY0, Y', hY'_cont, hY_d⟩ := hcl_acp
  let Y : ℝ → HEn hl := (waveGroup hl).toSemigroup.duhamel g Y₀
  let y : ℝ → H1Space hl := fun t ↦ hEnFst (Y t)
  let y' : ℝ → H1Space hl := fun t ↦ hEnFst (Y' t)
  let y'' : ℝ → L2Space l := fun t ↦ hEnSnd (Y' t)
  let y₂ : ℝ → H2Space hl := fun t ↦
    (ellipticOpEquiv hl).symm ((2 : ℝ) • h1ToL2L hl (y t) - hEnSnd (Y' t - g t))
  have hy₂_cont : ContinuousOn y₂ (Icc 0 T) := by
    have hY_cont : ContinuousOn Y (Icc 0 T) := fun t ht ↦ (hY_d t ht).2.1.continuousWithinAt
    have hg_cont : ContinuousOn g (Icc 0 T) := fun t ht ↦ (hg_deriv t ht).continuousWithinAt
    have hYfst : ContinuousOn y (Icc 0 T) :=
      ((hEnFstL hl).continuous.comp_continuousOn hY_cont).congr fun t _ ↦
        (hEnFstL_apply hl (Y t)).symm
    have h1 : ContinuousOn (fun t ↦ (2 : ℝ) • h1ToL2L hl (y t)) (Icc 0 T) :=
      ((h1ToL2L hl).continuous.comp_continuousOn hYfst).const_smul (2 : ℝ)
    have h2 : ContinuousOn (fun t ↦ hEnSnd (Y' t - g t)) (Icc 0 T) :=
      ((hEnSndL hl).continuous.comp_continuousOn (hY'_cont.sub hg_cont)).congr
        fun t _ ↦ (hEnSndL_apply hl (Y' t - g t)).symm
    exact (ellipticOpEquiv hl).symm.continuous.comp_continuousOn (h1.sub h2)
  have hunpack : ∀ t ∈ Icc 0 T,
      h2ToH1L hl (y₂ t) = y t ∧ h1ToL2L hl (y' t) = hEnSnd (Y t) ∧
        y'' t = bOp hl (y₂ t) + f₂ t := fun t ht ↦ by
    obtain ⟨hYt_dom, _, hY't_eq⟩ := hY_d t ht
    have hgen : (waveGroup hl).toSemigroup.generator = aOp hl := by
      rw [← StronglyContinuousGroup.generator_def, waveGroup_generator hl]
    have hYt_a : Y t ∈ aDomain hl := by
      rw [← aOp_domain hl, ← hgen]
      exact hYt_dom
    obtain ⟨u, v, hUv⟩ := (mem_aDomain_iff (Y t)).1 hYt_a
    have hAp : (waveGroup hl).toSemigroup.generator ⟨Y t, hYt_dom⟩ = mkHEn v (bOp hl u) := by
      have heq : (waveGroup hl).toSemigroup.generator ⟨Y t, hYt_dom⟩ =
          aOp hl ⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v),
            (aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl u v⟩ :=
        linearPMap_congr_apply hgen hYt_dom
          ((aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl u v) hUv
      exact heq.trans (aOp_apply_mk hl u v _)
    have hY't_mk : Y' t = mkHEn v (bOp hl u + f₂ t) := by
      rw [hY't_eq, hAp]
      apply hEn_ext <;> simp [g]
    have hy₂_u : y₂ t = u := by
      dsimp only [y₂, y]
      rw [hY't_eq, hAp, add_sub_cancel_right, hEnSnd_mkHEn, hUv, hEnFst_mkHEn]
      have hell : (2 : ℝ) • h1ToL2L hl (h2ToH1L hl u) - bOp hl u = ellipticOpEquiv hl u := by
        rw [ellipticOpEquiv_apply, ellipticOp_apply, b0Op_apply, two_smul]
        abel
      rw [hell, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨?_, ?_, ?_⟩
    · change h2ToH1L hl (y₂ t) = hEnFst (Y t)
      rw [hy₂_u, hUv, hEnFst_mkHEn]
    · dsimp only [y']
      rw [hY't_mk, hEnFst_mkHEn, hUv, hEnSnd_mkHEn]
    · dsimp only [y'']
      rw [hY't_mk, hEnSnd_mkHEn, hy₂_u]
  have hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t := fun t ht ↦
    (((hEnFstL hl).hasFDerivAt.comp_hasDerivWithinAt t (hY_d t ht).2.1).congr_deriv
      (hEnFstL_apply hl (Y' t))).congr
      (fun s _ ↦ (hEnFstL_apply hl (Y s)).symm) (hEnFstL_apply hl (Y t)).symm
  have hy''_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ h1ToL2L hl (y' s)) (y'' t) (Icc 0 T) t ∧
        y'' t = bOp hl (y₂ t) + f₂ t := fun t ht ↦ by
    have hd : HasDerivWithinAt (fun s ↦ hEnSnd (Y s)) (y'' t) (Icc 0 T) t :=
      (((hEnSndL hl).hasFDerivAt.comp_hasDerivWithinAt t (hY_d t ht).2.1).congr_deriv
        (hEnSndL_apply hl (Y' t))).congr
        (fun s _ ↦ (hEnSndL_apply hl (Y s)).symm) (hEnSndL_apply hl (Y t)).symm
    exact ⟨hd.congr (fun s hs ↦ (hunpack s hs).2.1) (hunpack t ht).2.1, (hunpack t ht).2.2⟩
  have hy0 : y 0 = hEnFst Y₀ := by
    dsimp only [y, Y]
    rw [hY0]
  have hy'0 : h1ToL2L hl (y' 0) = hEnSnd Y₀ := by
    dsimp only [Y] at hunpack
    rw [(hunpack 0 ⟨le_rfl, hT⟩).2.1, hY0]
  have hy'_cont : ContinuousOn y' (Icc 0 T) :=
    ((hEnFstL hl).continuous.comp_continuousOn hY'_cont).congr fun t _ ↦
      (hEnFstL_apply hl (Y' t)).symm
  have hy''_cont : ContinuousOn y'' (Icc 0 T) :=
    ((hEnSndL hl).continuous.comp_continuousOn hY'_cont).congr fun t _ ↦
      (hEnSndL_apply hl (Y' t)).symm
  have hy_cl : IsWaveClassicalSolution T hl Y₀ f₂ y y₂ :=
    ⟨hy0, hy₂_cont, fun t ht ↦ (hunpack t ht).1, y', hy'_cont, hy'0, hy_deriv, y'',
      hy''_cont, hy''_deriv⟩
  refine ⟨y, y₂, hy_cl, fun z z₂ hz_cl ↦ ?_⟩
  have hf₂_cont : ContinuousOn f₂ (Icc 0 T) := fun t ht ↦ (hf₂ t ht).continuousWithinAt
  have hf₂_int : IntegrableOn f₂ (Ioc 0 T) volume :=
    (hf₂_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg_eq : (fun s ↦ mkHEn 0 (f₂ s)) = g := funext fun s ↦ (sndHEnL_apply hl (f₂ s)).symm
  have hzy : EqOn z y (Icc 0 T) := fun t ht ↦ by
    have hz1 := hz_cl.eq_waveMildState hl hf₂_int ht
    rw [hg_eq] at hz1
    exact hz1
  refine ⟨hzy, fun t ht ↦ h2ToH1L_injective hl ?_⟩
  rw [hz_cl.2.2.1 t ht, (hunpack t ht).1, hzy ht]

end Papers.arxiv_2201_00580

end

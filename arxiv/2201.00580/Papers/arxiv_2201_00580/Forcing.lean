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

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2201_00580.Spaces
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Bochner Time-Slicing, Smooth Tensor Density, and $H^1$-Curve Pairings in $\mathbb{L}^2_T$

Constructs the Bochner time-slicing embedding of space-time forcing terms
$\mathcal{W} = (F, G) \in \mathbb{L}^2_T = L^2((0,T)\times(0,l)) \times L^2(0,T)$ into
$L^2(0, T; \mathbb{L}^2)$ and $L^2(0, T; \mathcal{H}_{\mathrm{en}})$, establishes density of
finite tensor sums of $C_c^\infty(0, T) \otimes L^2(0, l)$ sources together with explicit $C^1$
representatives, and embeds continuous $\mathbb{H}^1$-valued trajectories $(u(t))_{t \in [0, T]}$
into $\mathbb{L}^2_T$ via $(u(t, \cdot), u(t, 0))$ with Fubini pairing identities.

## Main declarations

* `Papers.arxiv_2201_00580.bulkTimeSlice`: time slice $t \mapsto F(t, \cdot) \in L^2(0, l)$.
* `Papers.arxiv_2201_00580.forceL2`, `Papers.arxiv_2201_00580.forceHEn`: Bochner forcing
  curves $\mathcal{W} \mapsto (F(t, \cdot), G(t), 0) \in \mathbb{L}^2$ and
  $(0, F(t, \cdot), G(t), 0) \in \mathcal{H}_{\mathrm{en}}$.
* `Papers.arxiv_2201_00580.smoothTensorSubmodule`,
  `Papers.arxiv_2201_00580.dense_smoothTensorSubmodule`,
  `Papers.arxiv_2201_00580.exists_c1_forceL2_of_mem_smoothTensorSubmodule`: dense $C^1$ forcing
  subspace in $\mathbb{L}^2_T$.
* `Papers.arxiv_2201_00580.h1CurveToL2T`: embeds $u \in C([0, T]; \mathbb{H}^1)$ as
  $(u(t, \cdot), u(t, 0)) \in \mathbb{L}^2_T$ with Fubini pairing and norm formulas.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec2`–`sec4`, L99–L120,
  L180–L339, L480–L531): identification of $\mathbb{L}^2_T$ with
  $L^2(0, T; L^2(0,l) \times \mathbb{R})$ and smooth approximation for variational IBP identities.

## Formalization Notes

* None.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Topology Distributions

namespace Papers.arxiv_2201_00580

open TauCeti

private lemma separableSpace_spatialL2 (l : ℝ) :
    TopologicalSpace.SeparableSpace (SpatialL2 l) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : TopologicalSpace.SeparableSpace (W1p0 volume (spatialOpens l) 2) :=
    W1p0.separableSpace (by norm_num)
  exact (W1p0.denseRange_valueL_two (mu := volume) (Omega := spatialOpens l)).separableSpace
    W1p0.valueL.continuous

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma prod_measure_ne_top (T l : ℝ) :
    ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) Set.univ ≠ ⊤ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo 0 l
  exact measure_ne_top _ _

private lemma sfinite_spatial (l : ℝ) : SFinite (volume.restrict (Ioo 0 l)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo 0 l
  infer_instance

private lemma sfinite_time (T : ℝ) : SFinite (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  infer_instance

private lemma memLp_two_integrable_inner {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t ↦ ⟪f t, g t⟫_ℝ) μ := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with t
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm (f t) (g t)

private lemma memLp_two_integrable_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun t ↦ ‖f t‖ ^ 2) μ :=
  (hf.norm.integrable_mul hf.norm).congr (Filter.Eventually.of_forall fun t ↦ (sq ‖f t‖).symm)

/-! ### 1. Bochner time-slicing of `SpaceTimeL2` and `TimeL2` -/

/-- Time slice `t ↦ F(t, ·) ∈ L²(0, l)` of a space-time function `F ∈ L²((0, T) × (0, l))`. -/
def bulkTimeSlice {T l : ℝ} (F : SpaceTimeL2 T l) (t : ℝ) : SpatialL2 l := by
  classical
  exact if h : MemLp (fun x ↦ F (t, x)) 2 (volume.restrict (Ioo 0 l)) then
    h.toLp (fun x ↦ F (t, x))
  else 0

/-- Almost every time slice of `F` agrees a.e. on `(0, l)` with `x ↦ F (t, x)`. -/
theorem bulkTimeSlice_ae {T l : ℝ} (F : SpaceTimeL2 T l) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (bulkTimeSlice F t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] fun x ↦ F (t, x) := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  filter_upwards [(Lp.memLp F).ae_memLp_prod_right] with t ht
  rw [bulkTimeSlice, dite_eq_left_of_eq_true (eq_true ht)]
  exact ht.coeFn_toLp

/-- Almost-everywhere `SpatialL2` enorm identity for `bulkTimeSlice`. -/
theorem enorm_bulkTimeSlice_ae {T l : ℝ} (F : SpaceTimeL2 T l) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖bulkTimeSlice F t‖ₑ = eLpNorm (fun x ↦ F (t, x)) 2 (volume.restrict (Ioo 0 l)) := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  filter_upwards [(Lp.memLp F).ae_memLp_prod_right] with t ht
  rw [bulkTimeSlice, dite_eq_left_of_eq_true (eq_true ht)]
  rw [Lp.eNorm_toLp]

/-- `bulkTimeSlice F` is `AEStronglyMeasurable` on `(0, T)`. -/
theorem aestronglyMeasurable_bulkTimeSlice {T l : ℝ} (F : SpaceTimeL2 T l) :
    AEStronglyMeasurable (bulkTimeSlice F) (volume.restrict (Ioo 0 T)) := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  have : TopologicalSpace.SeparableSpace (SpatialL2 l) := separableSpace_spatialL2 l
  rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]
  intro v
  have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.2 * F p)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) :=
    (Lp.aestronglyMeasurable v).comp_snd.mul (Lp.aestronglyMeasurable F)
  have hint := hprod.integral_prod_right' (μ := volume.restrict (Ioo 0 T))
    (ν := volume.restrict (Ioo 0 l))
  refine hint.congr ?_
  filter_upwards [bulkTimeSlice_ae F] with t ht
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- `bulkTimeSlice F` lies in `L²(0, T; SpatialL2 l)`. -/
theorem memLp_bulkTimeSlice {T l : ℝ} (F : SpaceTimeL2 T l) :
    MemLp (bulkTimeSlice F) 2 (volume.restrict (Ioo 0 T)) := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  rw [memLp_iff, ← eLpNorm_eNorm _ (aestronglyMeasurable_bulkTimeSlice F),
    eLpNorm_congr_ae (enorm_bulkTimeSlice_ae F),
    ← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable F)]
  exact Lp.eLpNorm_lt_top F

/-- `bulkTimeSlice F` is Bochner integrable on `(0, T)`. -/
theorem integrableOn_bulkTimeSlice {T l : ℝ} (F : SpaceTimeL2 T l) :
    IntegrableOn (bulkTimeSlice F) (Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  exact (memLp_bulkTimeSlice F).integrable one_le_two

/-- `bulkTimeSlice F` is Bochner integrable on `(0, T]`. -/
theorem integrableOn_Ioc_bulkTimeSlice {T l : ℝ} (F : SpaceTimeL2 T l) :
    IntegrableOn (bulkTimeSlice F) (Ioc 0 T) volume := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_bulkTimeSlice F

/-- Fubini inner product identity for `bulkTimeSlice`:
`∫ t in Ioo 0 T, ⟪bulkTimeSlice F₁ t, bulkTimeSlice F₂ t⟫ = ⟪F₁, F₂⟫`. -/
theorem integral_inner_bulkTimeSlice {T l : ℝ} (F₁ F₂ : SpaceTimeL2 T l) :
    ∫ t in Ioo 0 T, ⟪bulkTimeSlice F₁ t, bulkTimeSlice F₂ t⟫_ℝ = ⟪F₁, F₂⟫_ℝ := by
  have : SFinite (volume.restrict (Ioo 0 T)) := sfinite_time T
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ F₁ p * F₂ p)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) :=
    (Lp.memLp F₁).integrable_mul (Lp.memLp F₂)
  have hFub := integral_prod (fun p : ℝ × ℝ ↦ F₁ p * F₂ p) hprod_int
  have hL : ⟪F₁, F₂⟫_ℝ = ∫ p : ℝ × ℝ, F₁ p * F₂ p
      ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hL, hFub]
  refine integral_congr_ae ?_
  filter_upwards [bulkTimeSlice_ae F₁, bulkTimeSlice_ae F₂] with t ht₁ ht₂
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ht₁, ht₂] with x hx₁ hx₂
  simp only [RCLike.inner_apply, conj_trivial, hx₁, hx₂, mul_comm]

/-- Norm-squared Fubini identity: `∫ t in Ioo 0 T, ‖bulkTimeSlice F t‖ ^ 2 = ‖F‖ ^ 2`. -/
theorem integral_norm_sq_bulkTimeSlice {T l : ℝ} (F : SpaceTimeL2 T l) :
    ∫ t in Ioo 0 T, ‖bulkTimeSlice F t‖ ^ 2 = ‖F‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using integral_inner_bulkTimeSlice F F

theorem bulkTimeSlice_zero_ae {T l : ℝ} :
    bulkTimeSlice (0 : SpaceTimeL2 T l) =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  have hprod := Measure.ae_ae_of_ae_prod
    (Lp.coeFn_zero ℝ 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))))
  filter_upwards [bulkTimeSlice_ae (0 : SpaceTimeL2 T l), hprod] with t ht hpt
  apply Lp.ext
  filter_upwards [ht, hpt, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 l))] with x hx hpx hz
  rw [hx, hpx, Pi.zero_apply, Pi.zero_apply, hz, Pi.zero_apply]

theorem bulkTimeSlice_add_ae {T l : ℝ} (F₁ F₂ : SpaceTimeL2 T l) :
    bulkTimeSlice (F₁ + F₂) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ bulkTimeSlice F₁ t + bulkTimeSlice F₂ t := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  have hadd := Lp.coeFn_add F₁ F₂
  have hprod := Measure.ae_ae_of_ae_prod hadd
  filter_upwards [bulkTimeSlice_ae (F₁ + F₂), bulkTimeSlice_ae F₁, bulkTimeSlice_ae F₂, hprod]
    with t ht12 ht1 ht2 hpt
  apply Lp.ext
  filter_upwards [ht12, ht1, ht2, hpt, Lp.coeFn_add (bulkTimeSlice F₁ t) (bulkTimeSlice F₂ t)]
    with x hx12 hx1 hx2 hpx hsum
  rw [hx12, hsum, Pi.add_apply, hx1, hx2, hpx, Pi.add_apply]

theorem bulkTimeSlice_sub_ae {T l : ℝ} (F₁ F₂ : SpaceTimeL2 T l) :
    bulkTimeSlice (F₁ - F₂) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ bulkTimeSlice F₁ t - bulkTimeSlice F₂ t := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  have hsub := Lp.coeFn_sub F₁ F₂
  have hprod := Measure.ae_ae_of_ae_prod hsub
  filter_upwards [bulkTimeSlice_ae (F₁ - F₂), bulkTimeSlice_ae F₁, bulkTimeSlice_ae F₂, hprod]
    with t ht12 ht1 ht2 hpt
  apply Lp.ext
  filter_upwards [ht12, ht1, ht2, hpt, Lp.coeFn_sub (bulkTimeSlice F₁ t) (bulkTimeSlice F₂ t)]
    with x hx12 hx1 hx2 hpx hsum
  rw [hx12, hsum, Pi.sub_apply, hx1, hx2, hpx, Pi.sub_apply]

theorem bulkTimeSlice_smul_ae {T l : ℝ} (c : ℝ) (F : SpaceTimeL2 T l) :
    bulkTimeSlice (c • F) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ c • bulkTimeSlice F t := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  have hsmul := Lp.coeFn_smul c F
  have hprod := Measure.ae_ae_of_ae_prod hsmul
  filter_upwards [bulkTimeSlice_ae (c • F), bulkTimeSlice_ae F, hprod] with t htc ht hpt
  apply Lp.ext
  filter_upwards [htc, ht, hpt, Lp.coeFn_smul c (bulkTimeSlice F t)] with x hxc hx hpx hs
  rw [hxc, hs, Pi.smul_apply, hx, hpx, Pi.smul_apply]

theorem bulkTimeSlice_neg_ae {T l : ℝ} (F : SpaceTimeL2 T l) :
    bulkTimeSlice (-F) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -bulkTimeSlice F t := by
  simpa only [neg_one_smul] using bulkTimeSlice_smul_ae (-1 : ℝ) F

theorem integral_mul_timeL2 {T : ℝ} (G₁ G₂ : TimeL2 T) :
    ∫ t in Ioo 0 T, (G₁ t : ℝ) * G₂ t = ⟪G₁, G₂⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

theorem integral_sq_timeL2 {T : ℝ} (G : TimeL2 T) :
    ∫ t in Ioo 0 T, (G t : ℝ) ^ 2 = ‖G‖ ^ 2 := by
  simpa only [sq, real_inner_self_eq_norm_sq] using integral_mul_timeL2 G G

theorem integrableOn_timeL2 {T : ℝ} (G : TimeL2 T) :
    IntegrableOn (fun t ↦ (G t : ℝ)) (Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  exact (Lp.memLp G).integrable one_le_two

theorem integrableOn_Ioc_timeL2 {T : ℝ} (G : TimeL2 T) :
    IntegrableOn (fun t ↦ (G t : ℝ)) (Ioc 0 T) volume := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_timeL2 G

/-! ### 2. Bochner forcing curves `forceL2` and `forceHEn` -/

/-- Forcing curve `t ↦ (F(t, ·), G(t), 0) ∈ 𝕃²` associated to `W = (F, G) ∈ 𝕃²_T`. -/
def forceL2 {T l : ℝ} (W : L2TSpace T l) (t : ℝ) : L2Space l :=
  mkL2 (bulkTimeSlice (l2TFst W) t) (l2TSnd W t) 0

@[simp]
theorem l2Bulk_forceL2 {T l : ℝ} (W : L2TSpace T l) (t : ℝ) :
    l2Bulk (forceL2 W t) = bulkTimeSlice (l2TFst W) t := by
  rw [forceL2, l2Bulk_mkL2]

@[simp]
theorem l2Left_forceL2 {T l : ℝ} (W : L2TSpace T l) (t : ℝ) :
    l2Left (forceL2 W t) = l2TSnd W t := by
  rw [forceL2, l2Left_mkL2]

@[simp]
theorem l2Right_forceL2 {T l : ℝ} (W : L2TSpace T l) (t : ℝ) :
    l2Right (forceL2 W t) = 0 := by
  rw [forceL2, l2Right_mkL2]

theorem forceL2_zero_ae {T l : ℝ} :
    forceL2 (0 : L2TSpace T l) =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  filter_upwards [bulkTimeSlice_zero_ae (T := T) (l := l),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T))] with t hb hs
  apply l2Space_ext
  · rw [l2Bulk_forceL2, l2TFst_zero, hb, Pi.zero_apply, Pi.zero_apply, l2Bulk_zero]
  · rw [l2Left_forceL2, l2TSnd_zero, hs, Pi.zero_apply, Pi.zero_apply, l2Left_zero]
  · rw [l2Right_forceL2, Pi.zero_apply, l2Right_zero]

theorem norm_sq_forceL2 {T l : ℝ} (W : L2TSpace T l) (t : ℝ) :
    ‖forceL2 W t‖ ^ 2 = ‖bulkTimeSlice (l2TFst W) t‖ ^ 2 + (l2TSnd W t) ^ 2 := by
  rw [l2Space_norm_sq_eq, l2Bulk_forceL2, l2Left_forceL2, l2Right_forceL2]
  ring

private def bulkToL2L (l : ℝ) : SpatialL2 l →L[ℝ] L2Space l :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ mkL2 y 0 0
      map_add' := fun y₁ y₂ ↦ by apply l2Space_ext <;> simp
      map_smul' := fun c y ↦ by apply l2Space_ext <;> simp }
    1 fun y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg (mkL2 y 0 0)), l2Space_norm_sq_eq]
      simp [Real.sqrt_sq (norm_nonneg y)]

private def leftToL2L (l : ℝ) : ℝ →L[ℝ] L2Space l :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ mkL2 0 a 0
      map_add' := fun a₁ a₂ ↦ by apply l2Space_ext <;> simp
      map_smul' := fun c a ↦ by apply l2Space_ext <;> simp }
    1 fun a ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg (mkL2 (0 : SpatialL2 l) a 0)), l2Space_norm_sq_eq]
      simp [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma forceL2_eq_add_clm {T l : ℝ} (W : L2TSpace T l) (t : ℝ) :
    forceL2 W t = bulkToL2L l (bulkTimeSlice (l2TFst W) t) + leftToL2L l (l2TSnd W t) := by
  rw [bulkToL2L, leftToL2L, LinearMap.mkContinuous_apply, LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  apply l2Space_ext <;> simp [forceL2]

theorem aestronglyMeasurable_forceL2 {T l : ℝ} (W : L2TSpace T l) :
    AEStronglyMeasurable (forceL2 W) (volume.restrict (Ioo 0 T)) := by
  have h1 : AEStronglyMeasurable (fun t ↦ bulkToL2L l (bulkTimeSlice (l2TFst W) t))
      (volume.restrict (Ioo 0 T)) :=
    (bulkToL2L l).continuous.comp_aestronglyMeasurable (aestronglyMeasurable_bulkTimeSlice _)
  have h2 : AEStronglyMeasurable (fun t ↦ leftToL2L l (l2TSnd W t))
      (volume.restrict (Ioo 0 T)) :=
    (leftToL2L l).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (l2TSnd W))
  exact (h1.add h2).congr (Filter.Eventually.of_forall fun t ↦ (forceL2_eq_add_clm W t).symm)

theorem memLp_forceL2 {T l : ℝ} (W : L2TSpace T l) :
    MemLp (forceL2 W) 2 (volume.restrict (Ioo 0 T)) := by
  have hmem1 := (memLp_bulkTimeSlice (l2TFst W)).continuousLinearMap_comp (bulkToL2L l)
  have hmem2 := (Lp.memLp (l2TSnd W)).continuousLinearMap_comp (leftToL2L l)
  exact (hmem1.add hmem2).ae_eq (Filter.Eventually.of_forall fun t ↦ (forceL2_eq_add_clm W t).symm)

theorem integrableOn_forceL2 {T l : ℝ} (W : L2TSpace T l) :
    IntegrableOn (forceL2 W) (Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  exact (memLp_forceL2 W).integrable one_le_two

theorem integrableOn_Ioc_forceL2 {T l : ℝ} (W : L2TSpace T l) :
    IntegrableOn (forceL2 W) (Ioc 0 T) volume := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_forceL2 W

theorem integral_inner_forceL2 {T l : ℝ} (W₁ W₂ : L2TSpace T l) :
    ∫ t in Ioo 0 T, ⟪forceL2 W₁ t, forceL2 W₂ t⟫_ℝ = ⟪W₁, W₂⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  have hi1 : IntegrableOn (fun t ↦ ⟪bulkTimeSlice (l2TFst W₁) t, bulkTimeSlice (l2TFst W₂) t⟫_ℝ)
      (Ioo 0 T) volume :=
    memLp_two_integrable_inner (memLp_bulkTimeSlice (l2TFst W₁)) (memLp_bulkTimeSlice (l2TFst W₂))
  have hi2 : IntegrableOn (fun t ↦ (l2TSnd W₁ t : ℝ) * l2TSnd W₂ t) (Ioo 0 T) volume :=
    (Lp.memLp (l2TSnd W₁)).integrable_mul (Lp.memLp (l2TSnd W₂))
  have heq : (fun t ↦ ⟪forceL2 W₁ t, forceL2 W₂ t⟫_ℝ) =
      fun t ↦ ⟪bulkTimeSlice (l2TFst W₁) t, bulkTimeSlice (l2TFst W₂) t⟫_ℝ +
        (l2TSnd W₁ t : ℝ) * l2TSnd W₂ t := by
    ext t
    rw [l2Space_inner_eq, l2Bulk_forceL2, l2Bulk_forceL2, l2Left_forceL2, l2Left_forceL2,
      l2Right_forceL2, l2Right_forceL2, mul_zero, add_zero, real_inner_comm, L2.inner_def]
    congr 1
  rw [heq, integral_add hi1 hi2, integral_inner_bulkTimeSlice, integral_mul_timeL2,
    l2TSpace_inner_eq]

theorem integral_norm_sq_forceL2 {T l : ℝ} (W : L2TSpace T l) :
    ∫ t in Ioo 0 T, ‖forceL2 W t‖ ^ 2 = ‖W‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using integral_inner_forceL2 W W

theorem integral_norm_forceL2_le {T l : ℝ} (hT : 0 ≤ T) (W : L2TSpace T l) :
    ∫ t in Ioc 0 T, ‖forceL2 W t‖ ≤ Real.sqrt T * ‖W‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  rw [integral_Ioc_eq_integral_Ioo]
  have hmem := memLp_forceL2 W
  have hle := hmem.integral_norm_le_mul_eLpNorm one_le_two
  have hn : (eLpNorm (forceL2 W) 2 (volume.restrict (Ioo 0 T))).toReal = ‖W‖ := by
    have hsq : ((eLpNorm (forceL2 W) 2 (volume.restrict (Ioo 0 T))).toReal) ^ 2 = ‖W‖ ^ 2 := by
      have hto := hmem.norm_toLp_sq
      rw [← integral_norm_sq_forceL2 W, ← hto, Lp.norm_def,
        eLpNorm_congr_ae hmem.coeFn_toLp]
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hvol : ((volume.restrict (Ioo 0 T)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt T := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofNat,
      one_sub_div two_ne_zero, show (2 : ℝ) - 1 = 1 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT, Real.sqrt_eq_rpow, one_div]
  rwa [hn, hvol] at hle

theorem forceL2_add_ae {T l : ℝ} (W₁ W₂ : L2TSpace T l) :
    forceL2 (W₁ + W₂) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ forceL2 W₁ t + forceL2 W₂ t := by
  filter_upwards [bulkTimeSlice_add_ae (l2TFst W₁) (l2TFst W₂),
    Lp.coeFn_add (l2TSnd W₁) (l2TSnd W₂)] with t hb hs
  apply l2Space_ext
  · simp [forceL2, hb]
  · simp only [l2Left_forceL2, l2TSnd_add, l2Left_add]
    rw [hs, Pi.add_apply]
  · simp [forceL2]

theorem forceL2_sub_ae {T l : ℝ} (W₁ W₂ : L2TSpace T l) :
    forceL2 (W₁ - W₂) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ forceL2 W₁ t - forceL2 W₂ t := by
  filter_upwards [bulkTimeSlice_sub_ae (l2TFst W₁) (l2TFst W₂),
    Lp.coeFn_sub (l2TSnd W₁) (l2TSnd W₂)] with t hb hs
  apply l2Space_ext
  · simp [forceL2, hb]
  · simp only [l2Left_forceL2, l2TSnd_sub, l2Left_sub]
    rw [hs, Pi.sub_apply]
  · simp [forceL2]

theorem forceL2_smul_ae {T l : ℝ} (c : ℝ) (W : L2TSpace T l) :
    forceL2 (c • W) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ c • forceL2 W t := by
  filter_upwards [bulkTimeSlice_smul_ae c (l2TFst W),
    Lp.coeFn_smul c (l2TSnd W)] with t hb hs
  apply l2Space_ext
  · simp [forceL2, hb]
  · simp only [l2Left_forceL2, l2TSnd_smul, l2Left_smul]
    rw [hs, Pi.smul_apply, smul_eq_mul]
  · simp [forceL2]

theorem forceL2_neg_ae {T l : ℝ} (W : L2TSpace T l) :
    forceL2 (-W) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -forceL2 W t := by
  simpa only [neg_one_smul] using forceL2_smul_ae (-1 : ℝ) W

/-- Phase-space forcing curve `t ↦ (0, forceL2 W t) ∈ ℋ_{en}` for `(ACP)`. -/
def forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) (t : ℝ) : HEn hl :=
  mkHEn 0 (forceL2 W t)

@[simp]
theorem hEnFst_forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) (t : ℝ) :
    hEnFst (forceHEn hl W t) = 0 := by
  rw [forceHEn, hEnFst_mkHEn]

@[simp]
theorem hEnSnd_forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) (t : ℝ) :
    hEnSnd (forceHEn hl W t) = forceL2 W t := by
  rw [forceHEn, hEnSnd_mkHEn]

theorem forceHEn_zero_ae {T l : ℝ} (hl : 0 < l) :
    forceHEn hl (0 : L2TSpace T l) =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  filter_upwards [forceL2_zero_ae (T := T) (l := l)] with t ht
  apply hEn_ext <;> simp [forceHEn, ht]

@[simp]
theorem norm_forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) (t : ℝ) :
    ‖forceHEn hl W t‖ = ‖forceL2 W t‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hEn_norm_sq_eq, hEnFst_forceHEn,
    hEnSnd_forceHEn]
  simp

private def sndToHEnL {l : ℝ} (hl : 0 < l) : L2Space l →L[ℝ] HEn hl :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ mkHEn 0 v
      map_add' := fun v₁ v₂ ↦ by apply hEn_ext <;> simp
      map_smul' := fun c v ↦ by apply hEn_ext <;> simp }
    1 fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg (mkHEn (0 : H1Space hl) v)), hEn_norm_sq_eq]
      simp [Real.sqrt_sq (norm_nonneg v)]

private lemma forceHEn_eq_sndToHEnL {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    forceHEn hl W = fun t ↦ sndToHEnL hl (forceL2 W t) := rfl

theorem aestronglyMeasurable_forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    AEStronglyMeasurable (forceHEn hl W) (volume.restrict (Ioo 0 T)) := by
  rw [forceHEn_eq_sndToHEnL hl W]
  exact (sndToHEnL hl).continuous.comp_aestronglyMeasurable (aestronglyMeasurable_forceL2 W)

theorem memLp_forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    MemLp (forceHEn hl W) 2 (volume.restrict (Ioo 0 T)) := by
  rw [forceHEn_eq_sndToHEnL hl W]
  exact (memLp_forceL2 W).continuousLinearMap_comp (sndToHEnL hl)

theorem integrableOn_forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    IntegrableOn (forceHEn hl W) (Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  exact (memLp_forceHEn hl W).integrable one_le_two

theorem integrableOn_Ioc_forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    IntegrableOn (forceHEn hl W) (Ioc 0 T) volume := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_forceHEn hl W

theorem integral_norm_sq_forceHEn {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    ∫ t in Ioo 0 T, ‖forceHEn hl W t‖ ^ 2 = ‖W‖ ^ 2 := by
  simp only [norm_forceHEn]
  exact integral_norm_sq_forceL2 W

theorem integral_norm_forceHEn_le {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) (W : L2TSpace T l) :
    ∫ t in Ioc 0 T, ‖forceHEn hl W t‖ ≤ Real.sqrt T * ‖W‖ := by
  simp only [norm_forceHEn]
  exact integral_norm_forceL2_le hT W

theorem forceHEn_add_ae {T l : ℝ} (hl : 0 < l) (W₁ W₂ : L2TSpace T l) :
    forceHEn hl (W₁ + W₂) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ forceHEn hl W₁ t + forceHEn hl W₂ t := by
  filter_upwards [forceL2_add_ae W₁ W₂] with t ht
  ext <;> simp [forceHEn, ht]

theorem forceHEn_sub_ae {T l : ℝ} (hl : 0 < l) (W₁ W₂ : L2TSpace T l) :
    forceHEn hl (W₁ - W₂) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ forceHEn hl W₁ t - forceHEn hl W₂ t := by
  filter_upwards [forceL2_sub_ae W₁ W₂] with t ht
  ext <;> simp [forceHEn, ht]

theorem forceHEn_smul_ae {T l : ℝ} (hl : 0 < l) (c : ℝ) (W : L2TSpace T l) :
    forceHEn hl (c • W) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ c • forceHEn hl W t := by
  filter_upwards [forceL2_smul_ae c W] with t ht
  ext <;> simp [forceHEn, ht]

theorem forceHEn_neg_ae {T l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    forceHEn hl (-W) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -forceHEn hl W t := by
  simpa only [neg_one_smul] using forceHEn_smul_ae hl (-1 : ℝ) W

/-! ### 3. Dense smooth tensor forcing subspace and $C^1$ representatives -/

/-- Canonical `TimeL2 T` embedding of a smooth compactly supported test function `φ ∈ D(0, T)`. -/
private def testTimeLp {T : ℝ} (φ : 𝓓(timeOpens T, ℝ)) : TimeL2 T :=
  W1p.value (W1p.ofTestFunctionₗ volume (timeOpens T) 2 φ)

private lemma testTimeLp_ae {T : ℝ} (φ : 𝓓(timeOpens T, ℝ)) :
    (testTimeLp φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] φ :=
  W1p.value_ofTestFunctionₗ_ae φ

private lemma eq_zero_of_forall_inner_testTimeLp {T : ℝ} {g : TimeL2 T}
    (hg : ∀ φ : 𝓓(timeOpens T, ℝ), ⟪g, testTimeLp φ⟫_ℝ = 0) : g = 0 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hcl : IsClosed {w : W1p volume (timeOpens T) 2 | ⟪g, W1p.valueL w⟫_ℝ = 0} :=
    isClosed_eq ((continuous_const.inner continuous_id).comp W1p.valueL.continuous) continuous_const
  have hsub : Set.range (W1p.ofTestFunctionₗ volume (timeOpens T) 2) ⊆
      {w : W1p volume (timeOpens T) 2 | ⟪g, W1p.valueL w⟫_ℝ = 0} := by
    rintro _ ⟨φ, rfl⟩
    rw [Set.mem_ofPred_eq, W1p.valueL_apply]
    exact hg φ
  have hw1p0 : (w1p0Submodule volume (timeOpens T) 2 : Set _) ⊆
      {w : W1p volume (timeOpens T) 2 | ⟪g, W1p.valueL w⟫_ℝ = 0} := by
    rw [coe_w1p0Submodule]
    exact closure_minimal hsub hcl
  have hzero : ∀ v : W1p0 volume (timeOpens T) 2, ⟪g, W1p0.valueL v⟫_ℝ = 0 := fun v ↦ by
    rw [W1p0.valueL_apply, ← W1p.valueL_apply]
    exact hw1p0 v.2
  have hcl2 : IsClosed {y : TimeL2 T | ⟪g, y⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub2 : Set.range (W1p0.valueL (mu := volume) (Omega := timeOpens T) (p := 2)) ⊆
      {y : TimeL2 T | ⟪g, y⟫_ℝ = 0} := by
    rintro _ ⟨v, rfl⟩
    exact hzero v
  have hall := closure_minimal hsub2 hcl2
  rw [(W1p0.denseRange_valueL_two (mu := volume) (Omega := timeOpens T)).closure_range] at hall
  exact inner_self_eq_zero.mp (hall (Set.mem_univ g))

private def bulkTensorGen {T l : ℝ} (p : 𝓓(timeOpens T, ℝ) × SpatialL2 l) : L2TSpace T l :=
  mkL2T (MeasureTheory.Lp.prodMul (testTimeLp p.1) p.2) 0

private def bdryTensorGen {T l : ℝ} (ψ : 𝓓(timeOpens T, ℝ)) : L2TSpace T l :=
  mkL2T 0 (testTimeLp ψ)

/-- Dense submodule of finite linear combinations of smooth-in-time tensor sources
`(∑ φ_i(t) v_i(x), ∑ ψ_j(t))` in `𝕃²_T`. -/
def smoothTensorSubmodule (T l : ℝ) : Submodule ℝ (L2TSpace T l) :=
  Submodule.span ℝ (Set.range (bulkTensorGen (T := T) (l := l))) ⊔
    Submodule.span ℝ (Set.range (bdryTensorGen (T := T) (l := l)))

/-- `smoothTensorSubmodule T l` is dense in `𝕃²_T`. -/
theorem dense_smoothTensorSubmodule (T l : ℝ) :
    Dense (smoothTensorSubmodule T l : Set (L2TSpace T l)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo 0 l
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : (smoothTensorSubmodule T l).topologicalClosure = ⊤ by
    rw [htop]
    rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro W hW
  rw [Submodule.mem_orthogonal] at hW
  have hSnd : l2TSnd W = 0 := by
    apply eq_zero_of_forall_inner_testTimeLp
    intro ψ
    have h0 := hW (bdryTensorGen ψ)
      (Submodule.mem_sup_right (Submodule.subset_span ⟨ψ, rfl⟩))
    rw [bdryTensorGen, l2TSpace_inner_eq, l2TFst_mkL2T, l2TSnd_mkL2T, inner_zero_left, zero_add,
      real_inner_comm] at h0
    exact h0
  have hFst : l2TFst W = 0 := by
    apply Lp.ext
    refine (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero (l2TFst W) (by norm_num) (by norm_num)
      (fun s _ _ ↦ MeasureTheory.integrableOn_Lp_of_measure_ne_top _ one_le_two
        (measure_ne_top _ s)) fun s hs hfin ↦ ?_).trans (Lp.coeFn_zero _ _ _).symm
    refine TauCeti.setIntegral_eq_zero_of_forall_inner ?_ s hs hfin
    intro u v
    have hcont : Continuous fun a : TimeL2 T ↦ ⟪MeasureTheory.Lp.prodMul a v, l2TFst W⟫_ℝ := by
      let L : TimeL2 T →L[ℝ] SpaceTimeL2 T l := MeasureTheory.Lp.prodMulL.flip v
      have hL : (fun a : TimeL2 T ↦ ⟪MeasureTheory.Lp.prodMul a v, l2TFst W⟫_ℝ) =
          fun a : TimeL2 T ↦ ⟪L a, l2TFst W⟫_ℝ := by
        ext1 a
        exact congrArg (⟪·, l2TFst W⟫_ℝ) (MeasureTheory.Lp.prodMulL_apply a v).symm
      rw [hL]
      exact (continuous_id.inner continuous_const).comp L.continuous
    have hcl : IsClosed {a : TimeL2 T | ⟪MeasureTheory.Lp.prodMul a v, l2TFst W⟫_ℝ = 0} :=
      isClosed_eq hcont continuous_const
    have hsub : Set.range (W1p.ofTestFunctionₗ volume (timeOpens T) 2) ⊆
        {w : W1p volume (timeOpens T) 2 |
          ⟪MeasureTheory.Lp.prodMul (W1p.valueL w) v, l2TFst W⟫_ℝ = 0} := by
      rintro _ ⟨φ, rfl⟩
      have h0 := hW (bulkTensorGen (φ, v))
        (Submodule.mem_sup_left (Submodule.subset_span ⟨(φ, v), rfl⟩))
      rw [bulkTensorGen, l2TSpace_inner_eq, l2TFst_mkL2T, l2TSnd_mkL2T, inner_zero_left,
        add_zero] at h0
      rw [Set.mem_ofPred_eq, W1p.valueL_apply]
      exact h0
    have hclw : IsClosed {w : W1p volume (timeOpens T) 2 |
        ⟪MeasureTheory.Lp.prodMul (W1p.valueL w) v, l2TFst W⟫_ℝ = 0} :=
      isClosed_eq (hcont.comp W1p.valueL.continuous) continuous_const
    have hw0 : ∀ w : W1p0 volume (timeOpens T) 2,
        ⟪MeasureTheory.Lp.prodMul (W1p0.valueL w) v, l2TFst W⟫_ℝ = 0 := fun w ↦ by
      have hmin := closure_minimal hsub hclw
      rw [← coe_w1p0Submodule] at hmin
      rw [W1p0.valueL_apply, ← W1p.valueL_apply]
      exact hmin w.2
    have hsub2 : Set.range (W1p0.valueL (mu := volume) (Omega := timeOpens T) (p := 2)) ⊆
        {a : TimeL2 T | ⟪MeasureTheory.Lp.prodMul a v, l2TFst W⟫_ℝ = 0} := by
      rintro _ ⟨w, rfl⟩
      exact hw0 w
    have hall := closure_minimal hsub2 hcl
    rw [(W1p0.denseRange_valueL_two (mu := volume) (Omega := timeOpens T)).closure_range] at hall
    exact hall (Set.mem_univ u)
  exact l2TSpace_ext (hFst.trans l2TFst_zero.symm) (hSnd.trans l2TSnd_zero.symm)

private lemma bulkTimeSlice_prodMul_testTimeLp_ae {T l : ℝ}
    (φ : 𝓓(timeOpens T, ℝ)) (v : SpatialL2 l) :
    bulkTimeSlice (MeasureTheory.Lp.prodMul (testTimeLp φ) v) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ φ t • v := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  have h1 := MeasureTheory.Lp.coeFn_prodMul (testTimeLp φ) v
  have h2 := testTimeLp_ae φ
  have hprod_ae : (⇑(MeasureTheory.Lp.prodMul (testTimeLp φ) v)) =ᵐ[
      (volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))]
      fun p : ℝ × ℝ ↦ φ p.1 * v p.2 := by
    have hfst := ae_of_ae_fst (β := ℝ) (ν := volume.restrict (Ioo 0 l)) h2
    filter_upwards [h1, hfst] with p hp1 hp2
    rw [hp1, hp2]
  filter_upwards [bulkTimeSlice_ae (MeasureTheory.Lp.prodMul (testTimeLp φ) v),
    Measure.ae_ae_of_ae_prod hprod_ae] with t ht hpt
  apply Lp.ext
  filter_upwards [ht, hpt, Lp.coeFn_smul (φ t) v] with x hx hpx hs
  rw [hx, hs, Pi.smul_apply, smul_eq_mul, hpx]

/-- Every element `W ∈ smoothTensorSubmodule T l` admits a globally smooth (`ContDiff ℝ 1`)
representative `f : ℝ → 𝕃²` agreeing with `forceL2 W` a.e. on `(0, T)`. -/
theorem exists_c1_forceL2_of_mem_smoothTensorSubmodule {T l : ℝ} {W : L2TSpace T l}
    (hW : W ∈ smoothTensorSubmodule T l) :
    ∃ f : ℝ → L2Space l, ContDiff ℝ 1 f ∧
      f =ᵐ[volume.restrict (Ioo 0 T)] forceL2 W := by
  have hind : ∀ W ∈ Submodule.span ℝ (Set.range (bulkTensorGen (T := T) (l := l))) ⊔
      Submodule.span ℝ (Set.range (bdryTensorGen (T := T) (l := l))),
      ∃ f : ℝ → L2Space l, ContDiff ℝ 1 f ∧ f =ᵐ[volume.restrict (Ioo 0 T)] forceL2 W := by
    intro W hW
    rw [Submodule.mem_sup] at hW
    obtain ⟨W₁, hW₁, W₂, hW₂, rfl⟩ := hW
    have hpart1 : ∃ f₁ : ℝ → L2Space l, ContDiff ℝ 1 f₁ ∧
        f₁ =ᵐ[volume.restrict (Ioo 0 T)] forceL2 W₁ := by
      refine Submodule.span_induction ?_ ⟨0, contDiff_const, forceL2_zero_ae.symm⟩ ?_ ?_ hW₁
      · rintro _ ⟨⟨φ, v⟩, rfl⟩
        refine ⟨fun t ↦ φ t • mkL2 v 0 0,
          ((φ.contDiff.of_le (by simp)).smul contDiff_const), ?_⟩
        filter_upwards [bulkTimeSlice_prodMul_testTimeLp_ae φ v,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T))] with t ht h0
        apply l2Space_ext
        · simp [bulkTensorGen, forceL2, ht]
        · simp only [l2Left_smul, l2Left_mkL2, mul_zero, l2Left_forceL2]
          dsimp only [bulkTensorGen]
          rw [l2TSnd_mkL2T, h0, Pi.zero_apply]
        · simp [bulkTensorGen, forceL2]
      · rintro a b _ _ ⟨fa, hca, hae⟩ ⟨fb, hcb, hbe⟩
        refine ⟨fa + fb, hca.add hcb, ?_⟩
        filter_upwards [hae, hbe, forceL2_add_ae a b] with t hta htb htab
        rw [Pi.add_apply, hta, htb, htab]
      · rintro c a _ ⟨fa, hca, hae⟩
        refine ⟨c • fa, contDiff_const.smul hca, ?_⟩
        filter_upwards [hae, forceL2_smul_ae c a] with t hta htc
        rw [Pi.smul_apply, hta, htc]
    have hpart2 : ∃ f₂ : ℝ → L2Space l, ContDiff ℝ 1 f₂ ∧
        f₂ =ᵐ[volume.restrict (Ioo 0 T)] forceL2 W₂ := by
      refine Submodule.span_induction ?_ ⟨0, contDiff_const, forceL2_zero_ae.symm⟩ ?_ ?_ hW₂
      · rintro _ ⟨ψ, rfl⟩
        refine ⟨fun t ↦ ψ t • mkL2 (0 : SpatialL2 l) 1 0,
          ((ψ.contDiff.of_le (by simp)).smul contDiff_const), ?_⟩
        filter_upwards [testTimeLp_ae ψ, bulkTimeSlice_zero_ae (T := T) (l := l)] with t ht h0
        apply l2Space_ext
        · simp only [l2Bulk_smul, l2Bulk_mkL2, smul_zero, l2Bulk_forceL2, bdryTensorGen,
            l2TFst_mkL2T]
          rw [h0, Pi.zero_apply]
        · simp [bdryTensorGen, forceL2, ht]
        · simp [bdryTensorGen, forceL2]
      · rintro a b _ _ ⟨fa, hca, hae⟩ ⟨fb, hcb, hbe⟩
        refine ⟨fa + fb, hca.add hcb, ?_⟩
        filter_upwards [hae, hbe, forceL2_add_ae a b] with t hta htb htab
        rw [Pi.add_apply, hta, htb, htab]
      · rintro c a _ ⟨fa, hca, hae⟩
        refine ⟨c • fa, contDiff_const.smul hca, ?_⟩
        filter_upwards [hae, forceL2_smul_ae c a] with t hta htc
        rw [Pi.smul_apply, hta, htc]
    obtain ⟨f₁, hc₁, hae₁⟩ := hpart1
    obtain ⟨f₂, hc₂, hae₂⟩ := hpart2
    refine ⟨f₁ + f₂, hc₁.add hc₂, ?_⟩
    filter_upwards [hae₁, hae₂, forceL2_add_ae W₁ W₂] with t ht₁ ht₂ hsum
    rw [Pi.add_apply, ht₁, ht₂, hsum]
  exact hind W hW

/-! ### 4. Embedding continuous `ℍ¹` curves into `𝕃²_T` -/

/-- Jointly continuous representative `(t, x) ↦ u(t, x)` of a continuous `ℍ¹`-valued curve on
`[0, T]` extended constantly outside `[0, T] × [0, l]` via `projIcc`. -/
def h1PointwiseRep {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) (u : ℝ → H1Space hl)
    (t x : ℝ) : ℝ :=
  W1p.intervalRepresentativeL hl (h1ToW1pL hl (u (projIcc 0 T hT t))) (projIcc 0 l hl.le x)

theorem continuous_h1PointwiseRep {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {u : ℝ → H1Space hl}
    (hu : ContinuousOn u (Icc 0 T)) :
    Continuous (fun p : ℝ × ℝ ↦ h1PointwiseRep hT hl u p.1 p.2) := by
  have hu_proj : Continuous fun t : ℝ ↦ u (projIcc 0 T hT t) :=
    hu.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
      (projIcc 0 T hT t).2
  have hmap : Continuous fun t : ℝ ↦
      W1p.intervalRepresentativeL hl (h1ToW1pL hl (u (projIcc 0 T hT t))) :=
    (W1p.intervalRepresentativeL hl).continuous.comp ((h1ToW1pL hl).continuous.comp hu_proj)
  have hproj : Continuous (projIcc 0 l hl.le) := continuous_projIcc
  exact continuous_eval.comp ((hmap.comp continuous_fst).prodMk (hproj.comp continuous_snd))

@[simp]
theorem h1PointwiseRep_zero_right {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) (u : ℝ → H1Space hl)
    {t : ℝ} (ht : t ∈ Icc 0 T) : h1PointwiseRep hT hl u t 0 = h1Left (u t) := by
  rw [h1PointwiseRep, projIcc_of_mem hT ht, h1Left_eq, W1p.intervalTraceL_apply, projIcc_left]

private lemma h1PointwiseRep_memLp_bulk {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {u : ℝ → H1Space hl} (hu : ContinuousOn u (Icc 0 T)) :
    MemLp (fun p : ℝ × ℝ ↦ h1PointwiseRep hT hl u p.1 p.2) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) := by
  have : IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) :=
    ⟨lt_top_iff_ne_top.mpr (prod_measure_ne_top T l)⟩
  have hc := continuous_h1PointwiseRep hT hl hu
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable B ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))),
      p ∈ Ioo 0 T ×ˢ Ioo 0 l := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hae] with p hp
  exact hB p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)

private lemma h1Left_memLp_bdry {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {u : ℝ → H1Space hl} (hu : ContinuousOn u (Icc 0 T)) :
    MemLp (fun t : ℝ ↦ h1Left (u (projIcc 0 T hT t))) 2 (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  have heq : (fun t : ℝ ↦ h1Left (u (projIcc 0 T hT t))) =
      fun t : ℝ ↦ h1LeftL hl (u (projIcc 0 T hT t)) := funext fun t ↦ (h1LeftL_apply hl _).symm
  have hu_proj : Continuous fun t : ℝ ↦ h1Left (u (projIcc 0 T hT t)) := by
    rw [heq]
    exact (h1LeftL hl).continuous.comp
      (hu.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
        (projIcc 0 T hT t).2)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_proj.continuousOn
  refine MemLp.of_bound hu_proj.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hB t (Ioo_subset_Icc_self ht)

/-- Embeds a continuous trajectory `u ∈ C([0, T]; ℍ¹)` into `𝕃²_T` via `(u(t, ·), u(t, 0))`. -/
def h1CurveToL2T {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) (u : ℝ → H1Space hl)
    (hu : ContinuousOn u (Icc 0 T)) : L2TSpace T l :=
  mkL2T ((h1PointwiseRep_memLp_bulk hT hl hu).toLp _) ((h1Left_memLp_bdry hT hl hu).toLp _)

theorem bulkTimeSlice_l2TFst_h1CurveToL2T_ae {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (u : ℝ → H1Space hl) (hu : ContinuousOn u (Icc 0 T)) :
    bulkTimeSlice (l2TFst (h1CurveToL2T hT hl u hu)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ W1p.value (h1ToW1pL hl (u t)) := by
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial l
  have hcoe := (h1PointwiseRep_memLp_bulk hT hl hu).coeFn_toLp
  have hprod := Measure.ae_ae_of_ae_prod hcoe
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    bulkTimeSlice_ae (l2TFst (h1CurveToL2T hT hl u hu)), hprod] with t ht hbs hpt
  apply Lp.ext
  have hval := W1p.value_ae_eq_intervalRepresentativeL hl (h1ToW1pL hl (u t))
  filter_upwards [hbs, hpt, hval] with x hbx hpx hvx
  have hpr : projIcc 0 T hT t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem hT (Ioo_subset_Icc_self ht)
  rw [hbx]
  change (l2TFst (h1CurveToL2T hT hl u hu)) (t, x) = _
  dsimp only [h1CurveToL2T]
  rw [l2TFst_mkL2T, hpx, h1PointwiseRep, hpr, ← hvx]

theorem l2TSnd_h1CurveToL2T_ae {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (u : ℝ → H1Space hl) (hu : ContinuousOn u (Icc 0 T)) :
    (l2TSnd (h1CurveToL2T hT hl u hu) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ h1Left (u t) := by
  have hcoe := (h1Left_memLp_bdry hT hl hu).coeFn_toLp
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hcoe] with t ht hpt
  have hpr : projIcc 0 T hT t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem hT (Ioo_subset_Icc_self ht)
  dsimp only [h1CurveToL2T]
  rw [l2TSnd_mkL2T, hpt, hpr]

/-- Fubini pairing identity for `h1CurveToL2T`:
`⟪h1CurveToL2T hT hl u hu, W⟫_{𝕃²_T} = ∫ t in Ioo 0 T, ⟪h1ToL2L hl (u t), forceL2 W t⟫_{𝕃²}`. -/
theorem inner_h1CurveToL2T {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (u : ℝ → H1Space hl) (hu : ContinuousOn u (Icc 0 T)) (W : L2TSpace T l) :
    ⟪h1CurveToL2T hT hl u hu, W⟫_ℝ = ∫ t in Ioo 0 T, ⟪h1ToL2L hl (u t), forceL2 W t⟫_ℝ := by
  rw [l2TSpace_inner_eq, ← integral_inner_bulkTimeSlice, ← integral_mul_timeL2]
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  have hi1 : IntegrableOn (fun t ↦
      ⟪bulkTimeSlice (l2TFst (h1CurveToL2T hT hl u hu)) t, bulkTimeSlice (l2TFst W) t⟫_ℝ)
      (Ioo 0 T) volume :=
    memLp_two_integrable_inner (memLp_bulkTimeSlice (l2TFst (h1CurveToL2T hT hl u hu)))
      (memLp_bulkTimeSlice (l2TFst W))
  have hi2 : IntegrableOn (fun t ↦
      (l2TSnd (h1CurveToL2T hT hl u hu) : ℝ → ℝ) t * (l2TSnd W : ℝ → ℝ) t) (Ioo 0 T) volume :=
    (Lp.memLp (l2TSnd (h1CurveToL2T hT hl u hu))).integrable_mul (Lp.memLp (l2TSnd W))
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae ?_
  filter_upwards [bulkTimeSlice_l2TFst_h1CurveToL2T_ae hT hl u hu,
    l2TSnd_h1CurveToL2T_ae hT hl u hu] with t ht_bulk ht_bdry
  rw [ht_bulk, ht_bdry, l2Space_inner_eq, l2Bulk_h1ToL2L, l2Left_h1ToL2L, l2Right_h1ToL2L,
    l2Bulk_forceL2, l2Left_forceL2, l2Right_forceL2, mul_zero, add_zero, real_inner_comm,
    L2.inner_def]
  congr 1

/-- Interval integral variant of `inner_h1CurveToL2T` over `(0, T]` for `0 ≤ T`. -/
theorem inner_h1CurveToL2T_Ioc {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (u : ℝ → H1Space hl) (hu : ContinuousOn u (Icc 0 T)) (W : L2TSpace T l) :
    ⟪h1CurveToL2T hT hl u hu, W⟫_ℝ = ∫ t in Ioc 0 T, ⟪h1ToL2L hl (u t), forceL2 W t⟫_ℝ := by
  rw [inner_h1CurveToL2T hT hl u hu W, integral_Ioc_eq_integral_Ioo]

/-- Exact squared `𝕃²_T`-norm formula for `h1CurveToL2T`. -/
theorem norm_sq_h1CurveToL2T {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (u : ℝ → H1Space hl) (hu : ContinuousOn u (Icc 0 T)) :
    ‖h1CurveToL2T hT hl u hu‖ ^ 2 =
      ∫ t in Ioo 0 T, (‖W1p.value (h1ToW1pL hl (u t))‖ ^ 2 + (h1Left (u t)) ^ 2) := by
  rw [l2TSpace_norm_sq_eq, ← integral_norm_sq_bulkTimeSlice, ← integral_sq_timeL2]
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
  have hi1 : IntegrableOn (fun t ↦ ‖bulkTimeSlice (l2TFst (h1CurveToL2T hT hl u hu)) t‖ ^ 2)
      (Ioo 0 T) volume :=
    memLp_two_integrable_norm_sq (memLp_bulkTimeSlice _)
  have hi2 : IntegrableOn (fun t ↦ (l2TSnd (h1CurveToL2T hT hl u hu) t : ℝ) ^ 2)
      (Ioo 0 T) volume := by
    have hmul := (Lp.memLp (l2TSnd (h1CurveToL2T hT hl u hu))).integrable_mul
      (Lp.memLp (l2TSnd (h1CurveToL2T hT hl u hu)))
    exact hmul.congr (Filter.Eventually.of_forall fun t ↦ (sq _).symm)
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae ?_
  filter_upwards [bulkTimeSlice_l2TFst_h1CurveToL2T_ae hT hl u hu,
    l2TSnd_h1CurveToL2T_ae hT hl u hu] with t ht_bulk ht_bdry
  rw [ht_bulk, ht_bdry]

/-- Upper bound `‖h1CurveToL2T hT hl u hu‖ ^ 2 ≤ ∫ t in Ioo 0 T, ‖h1ToL2L hl (u t)‖ ^ 2`. -/
theorem norm_sq_h1CurveToL2T_le {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (u : ℝ → H1Space hl) (hu : ContinuousOn u (Icc 0 T)) :
    ‖h1CurveToL2T hT hl u hu‖ ^ 2 ≤ ∫ t in Ioo 0 T, ‖h1ToL2L hl (u t)‖ ^ 2 := by
  rw [norm_sq_h1CurveToL2T hT hl u hu]
  have h1 : IntegrableOn (fun t ↦ ‖W1p.value (h1ToW1pL hl (u t))‖ ^ 2 + (h1Left (u t)) ^ 2)
      (Ioo 0 T) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
    have hi1 : IntegrableOn (fun t ↦ ‖bulkTimeSlice (l2TFst (h1CurveToL2T hT hl u hu)) t‖ ^ 2)
        (Ioo 0 T) volume := memLp_two_integrable_norm_sq (memLp_bulkTimeSlice _)
    have hi2 : IntegrableOn (fun t ↦ (l2TSnd (h1CurveToL2T hT hl u hu) t : ℝ) ^ 2)
        (Ioo 0 T) volume := by
      have hmul := (Lp.memLp (l2TSnd (h1CurveToL2T hT hl u hu))).integrable_mul
        (Lp.memLp (l2TSnd (h1CurveToL2T hT hl u hu)))
      exact hmul.congr (Filter.Eventually.of_forall fun t ↦ (sq _).symm)
    refine (hi1.add hi2).congr ?_
    filter_upwards [bulkTimeSlice_l2TFst_h1CurveToL2T_ae hT hl u hu,
      l2TSnd_h1CurveToL2T_ae hT hl u hu] with t hb hd
    simp [hb, hd]
  have h2 : IntegrableOn (fun t ↦ ‖h1ToL2L hl (u t)‖ ^ 2) (Ioo 0 T) volume := by
    have hcont : ContinuousOn (fun t ↦ ‖h1ToL2L hl (u t)‖ ^ 2) (Icc 0 T) :=
      (((h1ToL2L hl).continuous.comp_continuousOn hu).norm).pow 2
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine setIntegral_mono_on h1 h2 measurableSet_Ioo fun t _ ↦ ?_
  rw [l2Space_norm_sq_eq, l2Bulk_h1ToL2L, l2Left_h1ToL2L, l2Right_h1ToL2L]
  linarith [sq_nonneg (h1Right (u t))]

theorem h1CurveToL2T_ext {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {u₁ u₂ : ℝ → H1Space hl} (hu₁ : ContinuousOn u₁ (Icc 0 T)) (hu₂ : ContinuousOn u₂ (Icc 0 T))
    (heq : EqOn u₁ u₂ (Icc 0 T)) :
    h1CurveToL2T hT hl u₁ hu₁ = h1CurveToL2T hT hl u₂ hu₂ := by
  have hinner : ∀ W : L2TSpace T l,
      ⟪h1CurveToL2T hT hl u₁ hu₁ - h1CurveToL2T hT hl u₂ hu₂, W⟫_ℝ = 0 := fun W ↦ by
    rw [inner_sub_left, inner_h1CurveToL2T, inner_h1CurveToL2T, sub_eq_zero]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [heq (Ioo_subset_Icc_self ht)]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner _))

theorem h1CurveToL2T_add {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {u₁ u₂ : ℝ → H1Space hl} (hu₁ : ContinuousOn u₁ (Icc 0 T)) (hu₂ : ContinuousOn u₂ (Icc 0 T)) :
    h1CurveToL2T hT hl (u₁ + u₂) (hu₁.add hu₂) =
      h1CurveToL2T hT hl u₁ hu₁ + h1CurveToL2T hT hl u₂ hu₂ := by
  have hinner : ∀ W : L2TSpace T l,
      ⟪h1CurveToL2T hT hl (u₁ + u₂) (hu₁.add hu₂) -
        (h1CurveToL2T hT hl u₁ hu₁ + h1CurveToL2T hT hl u₂ hu₂), W⟫_ℝ = 0 := fun W ↦ by
    rw [inner_sub_left, inner_add_left, inner_h1CurveToL2T, inner_h1CurveToL2T, inner_h1CurveToL2T]
    have hsum : (∫ t in Ioo 0 T, ⟪h1ToL2L hl ((u₁ + u₂) t), forceL2 W t⟫_ℝ) =
        (∫ t in Ioo 0 T, ⟪h1ToL2L hl (u₁ t), forceL2 W t⟫_ℝ) +
          ∫ t in Ioo 0 T, ⟪h1ToL2L hl (u₂ t), forceL2 W t⟫_ℝ := by
      have hi : ∀ (v : ℝ → H1Space hl), ContinuousOn v (Icc 0 T) →
          IntegrableOn (fun t ↦ ⟪h1ToL2L hl (v t), forceL2 W t⟫_ℝ) (Ioo 0 T) volume :=
        fun v hv ↦ by
          have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo 0 T
          have hc : Continuous (fun t ↦ h1ToL2L hl (v (projIcc 0 T hT t))) :=
            (h1ToL2L hl).continuous.comp
              (hv.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
                (projIcc 0 T hT t).2)
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
          have hm : MemLp (fun t ↦ h1ToL2L hl (v (projIcc 0 T hT t))) 2
              (volume.restrict (Ioo 0 T)) := by
            refine MemLp.of_bound hc.aestronglyMeasurable B ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hB t (Ioo_subset_Icc_self ht)
          refine (memLp_two_integrable_inner hm (memLp_forceL2 W)).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [projIcc_of_mem hT (Ioo_subset_Icc_self ht)]
      rw [← integral_add (hi u₁ hu₁) (hi u₂ hu₂)]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Pi.add_apply, map_add, inner_add_left]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner _))

theorem h1CurveToL2T_sub {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {u₁ u₂ : ℝ → H1Space hl} (hu₁ : ContinuousOn u₁ (Icc 0 T)) (hu₂ : ContinuousOn u₂ (Icc 0 T)) :
    h1CurveToL2T hT hl (u₁ - u₂) (hu₁.sub hu₂) =
      h1CurveToL2T hT hl u₁ hu₁ - h1CurveToL2T hT hl u₂ hu₂ := by
  have h := h1CurveToL2T_add hT hl hu₂ (hu₁.sub hu₂)
  have heq := h1CurveToL2T_ext hT hl (hu₂.add (hu₁.sub hu₂)) hu₁ (fun t _ ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel])
  rw [heq] at h
  exact eq_sub_of_add_eq' h.symm

theorem h1CurveToL2T_smul {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) (c : ℝ)
    {u : ℝ → H1Space hl} (hu : ContinuousOn u (Icc 0 T)) :
    h1CurveToL2T hT hl (c • u) (hu.const_smul c) = c • h1CurveToL2T hT hl u hu := by
  have hinner : ∀ W : L2TSpace T l,
      ⟪h1CurveToL2T hT hl (c • u) (hu.const_smul c) - c • h1CurveToL2T hT hl u hu, W⟫_ℝ = 0 :=
    fun W ↦ by
      rw [inner_sub_left, inner_smul_left, conj_trivial, inner_h1CurveToL2T, inner_h1CurveToL2T,
        ← integral_const_mul]
      have heq : (fun t ↦ ⟪h1ToL2L hl ((c • u) t), forceL2 W t⟫_ℝ) =
          fun t ↦ c * ⟪h1ToL2L hl (u t), forceL2 W t⟫_ℝ := by
        ext t
        rw [Pi.smul_apply, map_smul, inner_smul_left, conj_trivial]
      rw [heq, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner _))

@[simp]
theorem h1CurveToL2T_zero {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) :
    h1CurveToL2T hT hl (0 : ℝ → H1Space hl) continuousOn_const = 0 := by
  have h := h1CurveToL2T_smul hT hl 0 (u := (0 : ℝ → H1Space hl)) continuousOn_const
  simpa using h

end Papers.arxiv_2201_00580

end

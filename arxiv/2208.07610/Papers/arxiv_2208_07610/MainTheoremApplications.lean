module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Papers.arxiv_2208_07610.CompositeInvariantExamples
public import Papers.arxiv_2208_07610.MainTheorem
public import Papers.arxiv_2208_07610.MatrixActions
public import Papers.arxiv_2208_07610.SequentialAndCounterexample
public import Papers.arxiv_2208_07610.TriangularLikelihoodRatio
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.Geometry.RealAlgebraic.LebesgueZero
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.LinearAlgebra.Matrix.Cholesky.Coordinates
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Topology.Instances.Matrix

/-! # Applications of the Main Theorem and MCT Integrability Counterexample
Intended-domain instantiations of `main_theorem_kl_inf_eq`, `main_corollary_grow`, and
`also_regrow_of_moment` (`arXiv:2208.07610`, Sections 3, 6.1, 9) plus the sharpness counterexample
for the printed Bound-for-A MCT step (`HaarPaper.tex` L2007–2015):
1. `integrable_abs_llr_map_rpow`: data-processing pushforward of `(1 + ε)` LLR moments.
2. `scaleTTest_main_theorem_grow_regrow`: Gaussian t-test under `ScaleGroup` (`δ₀ = 0` vs `δ₁ = 1`).
3. `ltPosGaussian_main_theorem_grow_regrow` & `ltPos_sample_triangularMaxInv_invariance_and_lr`:
   lower-triangular Gaussian mean test under `LT⁺(d)` on `FullRankMatrix d n` (`d < n`).
4. `bound_for_A_mct_integrability_counterexample`: Haar-dominated model on `Multiplicative ℝ × ℕ`
   with `P₁ = Q₁` (`klDiv = 0`, all `(1 + ε)` LLR moments finite) and `-∫ log P_k^H(L) ∂Q^M = ⊤`. -/

public section
noncomputable section
open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal Matrix Pointwise MeasureTheory ProbabilityTheory
  Papers.arxiv_2208_07610
namespace Papers.arxiv_2208_07610

/-! ### Part 1: `(1 + ε)` LLR Moment Pushforward & Shared Infrastructure -/

section SharedHelpers

private lemma mul_abs_log_rpow_le_pow {p r : ℝ} (hp : 1 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * |Real.log r| ^ p ≤ p ^ p := by
  have hp0 : 0 < p := by linarith
  rcases hr0.eq_or_lt with rfl | hrpos
  · simp [Real.rpow_nonneg hp0.le]
  · set u : ℝ := -Real.log r; have hu0 : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hrpos.le hr1)
    have hexp : u / p ≤ Real.exp (u / p) := by linarith [Real.add_one_le_exp (u / p)]
    have hpow : (u / p) ^ p ≤ r⁻¹ := by
      have h1 := Real.rpow_le_rpow (div_nonneg hu0 hp0.le) hexp hp0.le
      rwa [← Real.exp_mul, div_mul_cancel₀ u hp0.ne', Real.exp_neg, Real.exp_log hrpos] at h1
    rw [abs_of_nonpos (Real.log_nonpos hrpos.le hr1)]
    calc r * u ^ p = r * (p ^ p * (u / p) ^ p) := by
          rw [Real.div_rpow hu0 hp0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp0 p).ne']
      _ ≤ r * (p ^ p * r⁻¹) := by gcongr
      _ = p ^ p := by field_simp [hrpos.ne']

/-- **Data-processing of `(1 + ε)` log-likelihood moments**: for probability measures `μ ≪ ν` and a
measurable statistic `m`, integrability of `|llr μ ν| ^ (1 + ε)` under `μ` (`0 < ε`) implies
integrability of `|llr (μ.map m) (ν.map m)| ^ (1 + ε)` under `μ.map m`. -/
theorem integrable_abs_llr_map_rpow {Ω ℳ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℳ]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    {m : Ω → ℳ} (hm : Measurable m) {ε : ℝ} (hε : 0 < ε)
    (hmom : Integrable (fun x ↦ |llr μ ν x| ^ (1 + ε)) μ) :
    Integrable (fun y ↦ |llr (μ.map m) (ν.map m) y| ^ (1 + ε)) (μ.map m) := by
  set p : ℝ := 1 + ε; have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun r ↦ max 1 r * (Real.log (max 1 r)) ^ p
  have hmax_pos : ∀ r : ℝ, 0 < max 1 r := fun r ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
  have hg_cont : Continuous g := (continuous_const.max continuous_id).mul <|
    ((continuous_const.max continuous_id).log fun r ↦ (hmax_pos r).ne').rpow_const
      fun _ ↦ Or.inr hp0.le
  have hg_mono : Monotone g := fun a b hab ↦
    mul_le_mul (max_le_max_left 1 hab) (Real.rpow_le_rpow (Real.log_nonneg (le_max_left 1 a))
      (Real.log_le_log (hmax_pos a) (max_le_max_left 1 hab)) hp0.le)
      (Real.rpow_nonneg (Real.log_nonneg (le_max_left 1 a)) p) (hmax_pos b).le
  have hg_eq : ∀ r : ℝ, 1 ≤ r → g r = r * (Real.log r) ^ p := fun r hr ↦ by
    simp [g, max_eq_right hr]
  have hg_zero : ∀ r : ℝ, r ≤ 1 → g r = 0 := fun r hr ↦ by
    simp [g, max_eq_left hr, Real.zero_rpow hp0.ne']
  have hg_cvx1 : ConvexOn ℝ (Ici (1 : ℝ)) g := by
    let g' : ℝ → ℝ := fun r ↦ (Real.log r) ^ p + p * (Real.log r) ^ (p - 1)
    have hderiv : ∀ r ∈ interior (Ici (1 : ℝ)), HasDerivAt g (g' r) r := fun r hr ↦ by
      rw [interior_Ici] at hr; have hr0 : 0 < r := zero_lt_one.trans hr
      have h1 : HasDerivAt (fun t ↦ t * (Real.log t) ^ p) (g' r) r := by
        have hpow := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (Real.log_pos hr).ne')).comp r
          (Real.hasDerivAt_log hr0.ne')
        refine ((hasDerivAt_id r).mul hpow).congr_deriv ?_
        change 1 * (Real.log r) ^ p + r * (p * (Real.log r) ^ (p - 1) * r⁻¹) = _
        dsimp only [g']; field_simp [hr0.ne']
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hr] with t ht using hg_eq t ht.le
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 1) hg_cont.continuousOn
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro a ha b hb hab
    have ha' : a ∈ interior (Ici (1 : ℝ)) := by rwa [interior_Ici]
    have hb' : b ∈ interior (Ici (1 : ℝ)) := by rwa [interior_Ici]
    rw [(hderiv a ha').deriv, (hderiv b hb').deriv]
    have hlab := Real.log_le_log (zero_lt_one.trans ha) hab
    exact add_le_add (Real.rpow_le_rpow (Real.log_pos ha).le hlab hp0.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_pos ha).le hlab (by linarith)) hp0.le)
  have hg_cvx0 : ConvexOn ℝ (Ici (0 : ℝ)) g := ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
    have hle : a * x + b * y ≤ a * max 1 x + b * max 1 y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_right 1 x) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 1 y) hb)
    have hgx : g (max 1 x) = g x := by simp [g]
    have hgy : g (max 1 y) = g y := by simp [g]
    simpa [smul_eq_mul, hgx, hgy] using
      (hg_mono hle).trans (hg_cvx1.2 (le_max_left 1 x) (le_max_left 1 y) ha hb hab)⟩
  have hg_int : Integrable (fun x ↦ g (μ.rnDeriv ν x).toReal) ν := by
    refine ((integrable_toReal_rnDeriv_mul_iff hμν).mpr hmom).mono'
      (hg_cont.measurable.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    set r := (μ.rnDeriv ν x).toReal
    have hgnn : 0 ≤ g r :=
      mul_nonneg (hmax_pos r).le (Real.rpow_nonneg (Real.log_nonneg (le_max_left 1 r)) p)
    rw [Real.norm_eq_abs, abs_of_nonneg hgnn, llr_def]; dsimp only
    rcases le_or_gt 1 r with h1 | h1
    · rw [hg_eq r h1, abs_of_nonneg (Real.log_nonneg h1)]
    · rw [hg_zero r h1.le]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
  have hmap_g := hg_cvx0.integrable_comp_rnDeriv_map hμν hm hg_cont.stronglyMeasurable
    hg_cont.continuousWithinAt hg_int
  refine (integrable_toReal_rnDeriv_mul_iff (hμν.map hm)).mp <|
    (hmap_g.add (integrable_const (p ^ p))).mono'
      (((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul
        ((continuous_abs.measurable.comp (measurable_llr _ _)).pow_const p)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
  set r := ((μ.map m).rnDeriv (ν.map m) y).toReal
  have hgnn : 0 ≤ g r :=
    mul_nonneg (hmax_pos r).le (Real.rpow_nonneg (Real.log_nonneg (le_max_left 1 r)) p)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (abs_nonneg _) p)), llr_def]; simp only [Pi.add_apply]
  rcases le_or_gt 1 r with h1 | h1
  · rw [hg_eq r h1, abs_of_nonneg (Real.log_nonneg h1)]; linarith [Real.rpow_nonneg hp0.le p]
  · linarith [mul_abs_log_rpow_le_pow hp1 ENNReal.toReal_nonneg h1.le]

/-- The `G`-invariant Markov kernel `g ↦ P.map (g • ·)` generated by a probability measure `P`. -/
def actionKernel (G : Type*) {X : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    (P : Measure X) [IsProbabilityMeasure P] : Kernel G X where
  toFun g := P.map (g • ·)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have heq : (fun g : G ↦ P.map (g • ·) s) =
        fun g ↦ ∫⁻ x, s.indicator (1 : X → ℝ≥0∞) (g • x) ∂P := funext fun g ↦ by
      rw [Measure.map_apply (continuous_const_smul g).measurable hs,
        ← lintegral_indicator_one (hs.preimage (continuous_const_smul g).measurable)]
      exact lintegral_congr fun x ↦ by by_cases hx : g • x ∈ s <;> simp [hx]
    rw [heq]
    exact ((measurable_const.indicator hs).comp continuous_smul.measurable).lintegral_prod_right'

scoped instance instIsMarkovKernelActionKernel {G X : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousSMul G X] (P : Measure X) [IsProbabilityMeasure P] :
    IsMarkovKernel (actionKernel G P) := ⟨fun g ↦
  ⟨by rw [actionKernel, Kernel.coe_mk, Measure.map_apply (continuous_const_smul g).measurable
    MeasurableSet.univ]; simp⟩⟩

@[simp]
lemma actionKernel_one (G : Type*) {X : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousSMul G X] (P : Measure X) [IsProbabilityMeasure P] : actionKernel G P 1 = P := by
  change P.map ((1 : G) • ·) = P; simp

lemma isGroupInvariantKernel_actionKernel (G : Type*) {X : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousSMul G X] (P : Measure X) [IsProbabilityMeasure P] :
    IsGroupInvariantKernel (actionKernel G P) := fun g h ↦ by
  change (P.map (h • ·)).map (g • ·) = P.map ((g * h) • ·)
  rw [Measure.map_map (continuous_const_smul g).measurable (continuous_const_smul h).measurable]
  congr 1; funext x; exact (mul_smul g h x).symm

private lemma measurableEmbedding_subtypeVal {E : Type*} [MeasurableSpace E] {Q : E → Prop}
    (hQ : MeasurableSet {x | Q x}) : MeasurableEmbedding (Subtype.val : {x // Q x} → E) :=
  MeasurableEmbedding.subtype_coe hQ

private lemma sigmaFinite_comap_sub {E : Type*} [MeasurableSpace E] {Q : E → Prop}
    (hQ : MeasurableSet {x | Q x}) (μ : Measure E) [SigmaFinite μ] :
    SigmaFinite (μ.comap (Subtype.val : {x // Q x} → E)) :=
  ⟨⟨{ set := fun n ↦ Subtype.val ⁻¹' (spanningSets μ n), set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [(measurableEmbedding_subtypeVal hQ).comap_apply]
        exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _))
          (measure_spanningSets_lt_top μ n)
      spanning := by rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ] }⟩⟩

private lemma map_val_comap_eq {E : Type*} [MeasurableSpace E] {Q : E → Prop}
    (hQ : MeasurableSet {x | Q x}) {P : Measure E} (hnull : P {x | Q x}ᶜ = 0) :
    (P.comap (Subtype.val : {x // Q x} → E)).map Subtype.val = P :=
  Measure.ext fun s hs ↦ by
    have hemb := measurableEmbedding_subtypeVal hQ
    have himg : (Subtype.val : {x // Q x} → E) '' (Subtype.val ⁻¹' s) = s ∩ {x | Q x} := by
      ext x; simp [and_comm]
    rw [Measure.map_apply hemb.measurable hs, hemb.comap_apply, himg]
    have hdiff : P (s \ {x | Q x}) = 0 := measure_mono_null (fun _ h ↦ h.2) hnull
    have hdisj : Disjoint (s ∩ {x | Q x}) (s \ {x | Q x}) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    conv_rhs => rw [← Set.inter_union_sdiff s {x | Q x}, measure_union hdisj (hs.diff hQ), hdiff,
      add_zero]

private lemma isProb_comap_sub {E : Type*} [MeasurableSpace E] {Q : E → Prop}
    (hQ : MeasurableSet {x | Q x}) {P : Measure E} [IsProbabilityMeasure P]
    (hnull : P {x | Q x}ᶜ = 0) : IsProbabilityMeasure (P.comap (Subtype.val : {x // Q x} → E)) :=
  ⟨by rw [(measurableEmbedding_subtypeVal hQ).comap_apply,
        Subtype.coe_image_univ, (prob_compl_eq_zero_iff hQ).mp hnull]⟩

private lemma ac_comap_sub {E : Type*} [MeasurableSpace E] {Q : E → Prop}
    (hQ : MeasurableSet {x | Q x}) {μ ν : Measure E} (h : μ ≪ ν) :
    μ.comap (Subtype.val : {x // Q x} → E) ≪ ν.comap Subtype.val :=
  Measure.AbsolutelyContinuous.mk fun _ _ h0 ↦ by
    have hemb := measurableEmbedding_subtypeVal hQ; rw [hemb.comap_apply] at h0 ⊢; exact h h0

private lemma isRelLeftInv_comap_sub {G E : Type*} [Group G] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [MulAction G E] [ContinuousConstSMul G E] {Q : E → Prop}
    (hQ : IsOpen {x | Q x}) (hinv : ∀ g : G, ∀ x, Q x → Q (g • x))
    [MulAction G {x // Q x}] [ContinuousConstSMul G {x // Q x}]
    (hcompat : ∀ (g : G) (x : {x // Q x}), (g • x).1 = g • x.1)
    {μ : Measure E} {χ : G →* ℝ≥0} (hμ : IsRelativelyLeftInvariantMeasure G μ χ) :
    IsRelativelyLeftInvariantMeasure G (μ.comap (Subtype.val : {x // Q x} → E)) χ := fun g ↦ by
  have hemb := measurableEmbedding_subtypeVal hQ.measurableSet
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (continuous_const_smul g).measurable hs, smul_apply, hemb.comap_apply,
    hemb.comap_apply]
  have himg : Subtype.val '' ((fun x : {x // Q x} ↦ g • x) ⁻¹' s) =
      (g • ·) ⁻¹' (Subtype.val '' s) := by
    ext x; constructor
    · rintro ⟨⟨x, hx⟩, hxs, rfl⟩; exact ⟨g • ⟨x, hx⟩, hxs, hcompat g ⟨x, hx⟩⟩
    · rintro ⟨⟨y, hy⟩, hys, hgx⟩
      have hgx' : g • x = y := hgx.symm
      have hxQ : Q x := by have := hinv g⁻¹ y hy; rwa [← hgx', inv_smul_smul] at this
      refine ⟨⟨x, hxQ⟩, ?_, rfl⟩
      change g • (⟨x, hxQ⟩ : {x // Q x}) ∈ s
      rwa [show g • (⟨x, hxQ⟩ : {x // Q x}) = ⟨y, hy⟩ from Subtype.ext (by rw [hcompat, hgx'])]
  rw [himg, ← Measure.map_apply (continuous_const_smul g).measurable
    (hemb.measurableSet_image.mpr hs), hμ g, smul_apply]

private lemma integrable_llr_rpow_comap_sub {E : Type*} [MeasurableSpace E] {Q : E → Prop}
    (hQ : MeasurableSet {x | Q x}) {P₁ P₀ : Measure E} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₀] (hnull₁ : P₁ {x | Q x}ᶜ = 0) (hnull₀ : P₀ {x | Q x}ᶜ = 0)
    (h10 : P₁ ≪ P₀) {p : ℝ} (hmom : Integrable (fun x ↦ |llr P₁ P₀ x| ^ p) P₁) :
    Integrable (fun x : {x // Q x} ↦ |llr (P₁.comap Subtype.val) (P₀.comap Subtype.val) x| ^ p)
      (P₁.comap Subtype.val) := by
  let f : {x // Q x} → E := Subtype.val
  have hemb : MeasurableEmbedding f := measurableEmbedding_subtypeVal hQ
  have _ := isProb_comap_sub hQ hnull₁; have _ := isProb_comap_sub hQ hnull₀
  have hmom' : Integrable (fun y ↦ |llr ((P₁.comap f).map f) ((P₀.comap f).map f) y| ^ p)
      ((P₁.comap f).map f) := by rwa [map_val_comap_eq hQ hnull₁, map_val_comap_eq hQ hnull₀]
  refine ((integrable_map_measure ((continuous_abs.measurable.comp
    (measurable_llr _ _)).pow_const p).aestronglyMeasurable hemb.measurable.aemeasurable).mp
    hmom').congr ?_
  filter_upwards [(ac_comap_sub hQ h10).ae_le (hemb.rnDeriv_map (P₁.comap f) (P₀.comap f))] with
    _ hx
  exact congrArg (fun r ↦ |Real.log r.toReal| ^ p) hx

private lemma pi_gaussianReal_one_withDensity {ι : Type*} [Fintype ι] (m : ι → ℝ) :
    Measure.pi (fun i ↦ gaussianReal (m i) 1) =
      volume.withDensity (fun x : ι → ℝ ↦ ∏ i, gaussianPDF (m i) 1 (x i)) := by
  have hf : ∀ i, gaussianReal (m i) 1 = volume.withDensity (gaussianPDF (m i) 1) :=
    fun i ↦ gaussianReal_of_var_ne_zero (m i) one_ne_zero
  have _ : ∀ i, SigmaFinite (volume.withDensity (gaussianPDF (m i) 1)) := fun i ↦ by
    rw [← hf i]; infer_instance
  rw [show Measure.pi (fun i ↦ gaussianReal (m i) 1) =
    Measure.pi fun i ↦ volume.withDensity (gaussianPDF (m i) 1) from
      congrArg Measure.pi (funext hf), TauCeti.pi_withDensity _ fun i ↦ measurable_gaussianPDF _ _]
  rfl

private lemma pi_gaussianReal_one_properties {ι : Type*} [Fintype ι] (m₀ m₁ : ι → ℝ) :
    let P₀ : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal (m₀ i) 1
    let P₁ : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal (m₁ i) 1
    P₀ ≪ volume ∧ P₁ ≪ volume ∧ volume ≪ P₀ ∧ P₁ ≪ P₀ ∧
      Integrable (fun x ↦ |llr P₁ P₀ x| ^ (1 + (1 : ℝ))) P₁ := by
  classical
  intro P₀ P₁
  have hP0_eq : P₀ = volume.withDensity (fun x ↦ ∏ i, gaussianPDF (m₀ i) 1 (x i)) :=
    pi_gaussianReal_one_withDensity m₀
  have hP1_eq : P₁ = volume.withDensity (fun x ↦ ∏ i, gaussianPDF (m₁ i) 1 (x i)) :=
    pi_gaussianReal_one_withDensity m₁
  have hmp0 : Measurable (fun x : ι → ℝ ↦ ∏ i, gaussianPDF (m₀ i) 1 (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDF _ _).comp (measurable_pi_apply i)
  have hvol_P0 : volume ≪ P₀ := by
    rw [hP0_eq]; refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hmp0] at h0; by_contra hne
    have _ : (ae (volume.restrict s)).NeBot :=
      ae_neBot.mpr (by rwa [ne_eq, Measure.restrict_eq_zero])
    obtain ⟨x, hx⟩ := h0.exists
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      rw [gaussianPDF_def]
      exact (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos (m₀ i) (1 : ℝ≥0) (x i) one_ne_zero)).ne')
      hx
  let L : (ι → ℝ) → ℝ := fun x ↦ ∑ i, ((m₁ i - m₀ i) * x i - (m₁ i ^ 2 - m₀ i ^ 2) / 2)
  have hL_meas : Measurable L := Finset.measurable_sum _ fun i _ ↦
    (measurable_const.mul (measurable_pi_apply i)).sub measurable_const
  have hg_meas : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (Real.exp (L x))) :=
    ENNReal.measurable_ofReal.comp hL_meas.exp
  have hP1_P0 : P₁ = P₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (L x))) :=
    Measure.ext fun s hs ↦ by
      rw [hP1_eq, hP0_eq, withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
        ← lintegral_indicator hs, lintegral_withDensity_eq_lintegral_mul _ hmp0
          (hg_meas.indicator hs)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ s
      · simp only [Pi.mul_apply, Set.indicator_of_mem hx, L, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [gaussianPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
        rw [mul_assoc, ← Real.exp_add]; congr 3; ring
      · simp [hx]
  have hP10 : P₁ ≪ P₀ := hP1_P0 ▸ withDensity_absolutelyContinuous _ _
  have hllr : llr P₁ P₀ =ᵐ[P₁] L := by
    filter_upwards [hP10.ae_le (hP1_P0.symm ▸ Measure.rnDeriv_withDensity P₀ hg_meas)] with x hx
    simp only [llr_def, hx, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  have hL_lp : MemLp L 2 P₁ := by
    change MemLp (fun x ↦ ∑ i ∈ Finset.univ, ((m₁ i - m₀ i) * x i - (m₁ i ^ 2 - m₀ i ^ 2) / 2)) 2 P₁
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
    have hi_lp : MemLp (fun x : ι → ℝ ↦ x i) 2 P₁ := by
      have hmp := (measurePreserving_eval (fun i ↦ gaussianReal (m₁ i) 1) i).map_eq
      have h2 : MemLp id 2 (P₁.map (eval i)) := hmp.symm ▸ memLp_id_gaussianReal 2
      exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp h2
    convert ((hi_lp.const_mul (m₁ i - m₀ i)).sub
      (memLp_const ((m₁ i ^ 2 - m₀ i ^ 2) / 2))).add ih using 1
    funext x; simp [Finset.sum_insert hi]
  have hL2 : Integrable (fun x ↦ |L x| ^ (1 + (1 : ℝ))) P₁ := by
    simpa [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs] using
      hL_lp.integrable_sq
  exact ⟨hP0_eq ▸ withDensity_absolutelyContinuous _ _,
    hP1_eq ▸ withDensity_absolutelyContinuous _ _, hvol_P0, hP10,
    hL2.congr (hllr.mono fun x hx ↦ by simp [hx])⟩

end SharedHelpers

/-! ### Part 2: Application 1 — Gaussian t-Test under `ScaleGroup` -/

section ScaleTTestApplication

/-- Non-zero first-coordinate sample space `{x : Fin 2 → ℝ // x 0 ≠ 0}` for the Gaussian t-test. -/
abbrev TTestSpace : Type := {x : Fin 2 → ℝ // x 0 ≠ 0}

scoped instance instIsTopologicalGroupScaleGroup : IsTopologicalGroup ScaleGroup where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_subtype_val.inv₀ fun c ↦ c.2.ne') _

scoped instance instLocallyCompactSpaceScaleGroup : LocallyCompactSpace ScaleGroup :=
  (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace

scoped instance instPolishSpaceScaleGroup : PolishSpace ScaleGroup :=
  (isOpen_Ioi (a := (0 : ℝ))).polishSpace

scoped instance instAmenableScaleGroup : Amenable ScaleGroup := Amenable.of_commGroup

private lemma isOpen_tTestSpaceSet : IsOpen {x : Fin 2 → ℝ | x 0 ≠ 0} :=
  isOpen_ne.preimage (continuous_apply 0)

scoped instance instLocallyCompactSpaceTTestSpace : LocallyCompactSpace TTestSpace :=
  isOpen_tTestSpaceSet.locallyCompactSpace

scoped instance instPolishSpaceTTestSpace : PolishSpace TTestSpace :=
  isOpen_tTestSpaceSet.polishSpace

/-- Positive scaling action of `ScaleGroup` on `TTestSpace`. -/
scoped instance instMulActionScaleGroupTTestSpace : MulAction ScaleGroup TTestSpace where
  smul c x := ⟨scaleDataAction c x.1, mul_ne_zero c.2.ne' x.2⟩
  one_smul x := Subtype.ext <| funext fun i ↦ by change (1 : ScaleGroup).1 * x.1 i = x.1 i; simp
  mul_smul c₁ c₂ x := Subtype.ext <| funext fun i ↦ by
    change (c₁.1 * c₂.1) * x.1 i = c₁.1 * (c₂.1 * x.1 i); ring

scoped instance instContinuousSMulScaleGroupTTestSpace : ContinuousSMul ScaleGroup TTestSpace where
  continuous_smul := Continuous.subtype_mk (continuous_pi fun i ↦
    (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _

scoped instance instProperSMulScaleGroupTTestSpace : ProperSMul ScaleGroup TTestSpace := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 y x hlim ↦ ?_⟩
  have h1 : Tendsto (fun p : ScaleGroup × TTestSpace ↦ p.1.1 * p.2.1 0) 𝒰 (𝓝 (y.1 0)) :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).tendsto (y, x)
      |>.comp hlim
  have h2 : Tendsto (fun p : ScaleGroup × TTestSpace ↦ p.2.1 0) 𝒰 (𝓝 (x.1 0)) :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).tendsto (y, x)
      |>.comp hlim
  have hdiv : Tendsto (fun p : ScaleGroup × TTestSpace ↦ p.1.1) 𝒰 (𝓝 (y.1 0 / x.1 0)) :=
    (h1.div h2 x.2).congr' (.of_forall fun p ↦ mul_div_cancel_right₀ p.1.1 p.2.2)
  have hpos : 0 < y.1 0 / x.1 0 :=
    (ge_of_tendsto hdiv (.of_forall fun p ↦ p.1.2.le)).lt_of_ne' (div_ne_zero y.2 x.2)
  exact ⟨⟨y.1 0 / x.1 0, hpos⟩,
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : ScaleGroup → ℝ)).tendsto_nhds_iff.mpr hdiv⟩

/-- Restricted unit-scale Gaussian law `N(μ₀, 1)^⊗2` on `TTestSpace`. -/
def tTestRestrictedGaussian (μ₀ : ℝ) : Measure TTestSpace :=
  (tTestGaussianMeasure 1 (μ₀, 1)).comap Subtype.val

private lemma tTestGaussian_compl_null (μ₀ : ℝ) :
    tTestGaussianMeasure 1 (μ₀, 1) {x : Fin 2 → ℝ | x 0 ≠ 0}ᶜ = 0 := by
  have heq : {x : Fin 2 → ℝ | x 0 ≠ 0}ᶜ = (fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' {0} := by ext x; simp
  have hpi : tTestGaussianMeasure 1 (μ₀, 1) = Measure.pi fun _ : Fin 2 ↦ gaussianReal μ₀ 1 := by
    rw [tTestGaussianMeasure_def]; congr 1; funext _; congr 1; ext; simp
  rw [heq, hpi]
  have _ : NullSingletonClass (gaussianReal μ₀ 1) := nullSingletonClass_gaussianReal one_ne_zero
  simpa [measure_singleton] using (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal μ₀ 1) 0
    ).measure_preimage (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet

scoped instance instIsProbabilityMeasureTTestRestricted (μ₀ : ℝ) :
    IsProbabilityMeasure (tTestRestrictedGaussian μ₀) :=
  isProb_comap_sub isOpen_tTestSpaceSet.measurableSet (tTestGaussian_compl_null μ₀)

/-- **Concrete Application 1 (Gaussian t-test under `ScaleGroup`)**: for `δ₀ = 0` vs `δ₁ = 1` on
`TTestSpace` with maximal invariant `m(x) = tTestMaxInv x.1`, every assumption of
`main_theorem_kl_inf_eq`, `main_corollary_grow`, and `also_regrow_of_moment` holds, yielding KL
minimization along right-Haar Følner priors, GROW & REGROW optimality of `T*`, and
`0 < growObjective κ₁ T*`. -/
theorem scaleTTest_main_theorem_grow_regrow :
    let κ₀ : Kernel ScaleGroup TTestSpace := actionKernel ScaleGroup (tTestRestrictedGaussian 0)
    let κ₁ : Kernel ScaleGroup TTestSpace := actionKernel ScaleGroup (tTestRestrictedGaussian 1)
    let m : TTestSpace → (Fin 2 → ℝ) := fun x ↦ tTestMaxInv x.1
    let Tstar : TTestSpace → ℝ := fun x ↦ (((κ₁ 1).map m).rnDeriv ((κ₀ 1).map m) (m x)).toReal
    let lam : Measure ScaleGroup := Measure.haar
    ((⨅ (π₀ : Measure ScaleGroup) (_ : IsProbabilityMeasure π₀)
      (π₁ : Measure ScaleGroup) (_ : IsProbabilityMeasure π₁),
        klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
      klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)) ∧
    (∃ J K L : ℕ → Set ScaleGroup,
      (∀ i, IsProbabilityMeasure (normalizedRestriction lam.inv (J i * K i * L i))) ∧
      Tendsto (fun i ↦ klDiv (mixtureMeasure κ₁ (normalizedRestriction lam.inv (J i * K i * L i)))
        (mixtureMeasure κ₀ (normalizedRestriction lam.inv (J i * K i * L i))))
        atTop (𝓝 (klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)))) ∧
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ IsRelGrowEStatistic κ₀ κ₁ Tstar ∧
    growObjective κ₁ Tstar = (klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)).toReal ∧
    0 < growObjective κ₁ Tstar := by
  intro κ₀ κ₁ m Tstar lam
  have hfree : IsFreeAction ScaleGroup TTestSpace := fun c x hcx ↦ Subtype.ext <| by
    have h0 : c.1 * x.1 0 = x.1 0 := congrFun (congrArg Subtype.val hcx) 0
    exact mul_right_cancel₀ x.2 (by simpa using h0)
  have hm_meas : Measurable m := measurable_tTestMaxInv.comp measurable_subtype_coe
  have hm_max : IsMaximalInvariant ScaleGroup m :=
    ⟨fun c x ↦ ((tTestMaxInv_maxInv x.2 (mul_ne_zero c.2.ne' x.2)).mpr ⟨c, rfl⟩).symm,
     fun x y hxy ↦ by
      obtain ⟨c, hc⟩ := (tTestMaxInv_maxInv x.2 y.2).mp hxy; exact ⟨c, Subtype.ext hc⟩⟩
  let _ : MulAction ScaleGroup (Fin 2 → ℝ) :=
    { smul := scaleDataAction
      one_smul := fun x ↦ funext fun i ↦ by change (1 : ScaleGroup).1 * x i = x i; simp
      mul_smul := fun c₁ c₂ x ↦ funext fun i ↦ by
        change (c₁.1 * c₂.1) * x i = c₁.1 * (c₂.1 * x i); ring }
  have _ : ContinuousConstSMul ScaleGroup (Fin 2 → ℝ) := ⟨fun c ↦
    continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)⟩
  let χ : ScaleGroup →* ℝ≥0 :=
    { toFun := fun c ↦ Real.toNNReal (c.1 ^ 2)
      map_one' := by ext; change max ((1 : ℝ) ^ 2) 0 = 1; norm_num
      map_mul' := fun a b ↦ by
        ext; simp [Real.coe_toNNReal _ (sq_nonneg _),
          Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_pow] }
  have hχ_meas : Measurable χ := (continuous_subtype_val.pow 2).measurable.real_toNNReal
  have hvol_rel : IsRelativelyLeftInvariantMeasure ScaleGroup (volume : Measure (Fin 2 → ℝ)) χ :=
    fun c ↦ by
      let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := c.1 • LinearMap.id
      have hf_det : LinearMap.det f = c.1 ^ 2 := by simp [f, LinearMap.det_smul]
      have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := (volume : Measure (Fin 2 → ℝ))) (f := f) (by rw [hf_det]; exact pow_ne_zero 2 c.2.ne')
      change (volume : Measure (Fin 2 → ℝ)).map f = _
      rw [hmap, hf_det, abs_inv, abs_of_pos (pow_pos c.2 2),
        ENNReal.ofReal_inv_of_pos (pow_pos c.2 2)]; rfl
  let μ : Measure TTestSpace := (volume : Measure (Fin 2 → ℝ)).comap Subtype.val
  have _ : SigmaFinite μ := sigmaFinite_comap_sub isOpen_tTestSpaceSet.measurableSet volume
  have hμ_rel : IsRelativelyLeftInvariantMeasure ScaleGroup μ χ :=
    isRelLeftInv_comap_sub isOpen_tTestSpaceSet (fun c x hx ↦ mul_ne_zero c.2.ne' hx)
      (fun _ _ ↦ rfl) hvol_rel
  obtain ⟨h0v, h1v, _, h10, hmom_pi⟩ :=
    pi_gaussianReal_one_properties (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
  have hpi : ∀ μ₀ : ℝ, tTestGaussianMeasure 1 (μ₀, 1) =
      Measure.pi fun _ : Fin 2 ↦ gaussianReal μ₀ 1 := fun μ₀ ↦ by
    rw [tTestGaussianMeasure_def]; congr 1; funext _; congr 1; ext; simp
  have hdom₀ : κ₀ 1 ≪ μ := by
    rw [actionKernel_one]; exact ac_comap_sub isOpen_tTestSpaceSet.measurableSet (hpi 0 ▸ h0v)
  have hdom₁ : κ₁ 1 ≪ μ := by
    rw [actionKernel_one]; exact ac_comap_sub isOpen_tTestSpaceSet.measurableSet (hpi 1 ▸ h1v)
  have hQP : κ₁ 1 ≪ κ₀ 1 := by
    rw [actionKernel_one, actionKernel_one]
    exact ac_comap_sub isOpen_tTestSpaceSet.measurableSet (hpi 0 ▸ hpi 1 ▸ h10)
  have hmomX : Integrable (fun x ↦ |llr (κ₁ 1) (κ₀ 1) x| ^ (1 + (1 : ℝ))) (κ₁ 1) := by
    rw [actionKernel_one, actionKernel_one]
    exact integrable_llr_rpow_comap_sub isOpen_tTestSpaceSet.measurableSet
      (tTestGaussian_compl_null 1) (tTestGaussian_compl_null 0) (hpi 0 ▸ hpi 1 ▸ h10)
      (hpi 0 ▸ hpi 1 ▸ hmom_pi)
  have hmomM := integrable_abs_llr_map_rpow hQP hm_meas zero_lt_one hmomX
  obtain ⟨hinf, hseq⟩ := main_theorem_kl_inf_eq hfree hm_meas hm_max
    (isGroupInvariantKernel_actionKernel ScaleGroup _)
    (isGroupInvariantKernel_actionKernel ScaleGroup _)
    hχ_meas hμ_rel hdom₀ hdom₁ hQP zero_lt_one hmomX hmomM
  obtain ⟨_, hgrow, hregrow, hobj⟩ := also_regrow_of_moment hfree hm_meas hm_max
    (isGroupInvariantKernel_actionKernel ScaleGroup _)
    (isGroupInvariantKernel_actionKernel ScaleGroup _)
    hχ_meas hμ_rel hdom₀ hdom₁ hQP zero_lt_one hmomX hmomM
  have hne : (κ₁ 1).map m ≠ (κ₀ 1).map m := by
    intro heq
    let S : Set (Fin 2 → ℝ) := {y | 0 < y 0}
    have hS : MeasurableSet S := (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
    have heval : ∀ μ₀ : ℝ, (tTestRestrictedGaussian μ₀).map m S = gaussianReal μ₀ 1 (Ioi 0) :=
      fun μ₀ ↦ by
        have hpre : m ⁻¹' S = Subtype.val ⁻¹' ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' Ioi 0) := by
          ext ⟨x, hx⟩; simp [m, S, tTestMaxInv_apply, div_pos_iff_of_pos_right (abs_pos.mpr hx)]
        rw [Measure.map_apply hm_meas hS, hpre, ← Measure.map_apply measurable_subtype_coe
            ((measurable_pi_apply 0) measurableSet_Ioi), tTestRestrictedGaussian,
          map_val_comap_eq isOpen_tTestSpaceSet.measurableSet (tTestGaussian_compl_null μ₀), hpi]
        exact (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal μ₀ 1) 0).measure_preimage
          measurableSet_Ioi.nullMeasurableSet
    have hEqS := congrArg (fun ν : Measure (Fin 2 → ℝ) ↦ ν S) heq
    rw [actionKernel_one, actionKernel_one, heval 1, heval 0] at hEqS
    have hshift : gaussianReal 1 1 (Ioi 0) = gaussianReal 0 1 (Ioi (-1)) := by
      have hadd := gaussianReal_map_add_const (μ := 0) (v := 1) 1; rw [zero_add] at hadd
      rw [← hadd, Measure.map_apply (measurable_add_const (1 : ℝ)) measurableSet_Ioi]
      congr 1; ext t; simp only [mem_preimage, mem_Ioi]; constructor <;> intro <;> linarith
    have hsplit : Ioi (-1 : ℝ) = Ioi 0 ∪ Ioc (-1) 0 := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ (lt_or_ge 0 t).imp id fun ht ↦ ⟨h, ht⟩,
        fun h ↦ h.elim (fun ht ↦ by linarith) fun h ↦ h.1⟩
    have hdisj : Disjoint (Ioi (0 : ℝ)) (Ioc (-1) 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1
    rw [hshift, hsplit, measure_union hdisj measurableSet_Ioc] at hEqS
    have hzero : gaussianReal 0 1 (Ioc (-1) 0) = 0 := by
      by_contra hne0; exact (ENNReal.lt_add_right (measure_ne_top _ _) hne0).ne hEqS.symm
    have _ : (gaussianReal 0 1).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
    exact (isOpen_Ioo.measure_pos _ ⟨-1 / 2, by norm_num, by norm_num⟩).ne'
      (measure_mono_null Ioo_subset_Ioc_self hzero)
  have hfinM := (klDiv_ne_top_of_integrable_abs_llr_rpow (hQP.map hm_meas) zero_lt_one hmomM).2.1
  exact ⟨hinf, hseq, hgrow, hregrow, hobj,
    hobj ▸ ENNReal.toReal_pos (fun h0 ↦ hne (klDiv_eq_zero_iff.mp h0)) hfinM⟩

end ScaleTTestApplication

/-! ### Part 3: Application 2 — Lower-Triangular Gaussian Mean Test under `LT⁺(d)` -/

section LowerTriangularApplication

variable {d n : ℕ}

/-- Group homomorphism embedding `LT⁺(d)` into `GL (Fin d) ℝ`. -/
def ltPosToGL (d : ℕ) : PosDiagLowerTriangular d →* GL (Fin d) ℝ where
  toFun L := Matrix.GeneralLinearGroup.mkOfDetNeZero L.1 (det_pos_ltPos L).ne'
  map_one' := Units.ext (by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero])
  map_mul' _ _ := Units.ext (by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero])

@[scoped simp]
lemma ltPosToGL_val (L : PosDiagLowerTriangular d) :
    ((ltPosToGL d L : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = L.1 := by
  simp [ltPosToGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private lemma isOpen_posDiagCoords (d : ℕ) :
    IsOpen {x : lowerTriangle d → ℝ | ∀ i : Fin d, 0 < x ⟨(i, i), le_rfl⟩} := by
  rw [show {x : lowerTriangle d → ℝ | ∀ i : Fin d, 0 < x ⟨(i, i), le_rfl⟩} =
    ⋂ i : Fin d, {x | 0 < x ⟨(i, i), le_rfl⟩} by ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply _)

private def matrixHomeo (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ ≃ₜ (Fin d → Fin n → ℝ) where
  toFun X := X
  invFun X := Matrix.of X
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

scoped instance instLocallyCompactSpacePosDiagLowerTriangular :
    LocallyCompactSpace (PosDiagLowerTriangular d) := by
  have _ : LocallyCompactSpace (PosDiagLowerCoordinates d) :=
    (isOpen_posDiagCoords d).locallyCompactSpace
  exact (lowerTriangleCoordinatesHomeomorph d).isClosedEmbedding.locallyCompactSpace

scoped instance instPolishSpacePosDiagLowerTriangular :
    PolishSpace (PosDiagLowerTriangular d) := by
  have _ : PolishSpace (PosDiagLowerCoordinates d) := (isOpen_posDiagCoords d).polishSpace
  exact (lowerTriangleCoordinatesHomeomorph d).isClosedEmbedding.polishSpace

scoped instance instLocallyCompactSpaceFullRankMatrix :
    LocallyCompactSpace (FullRankMatrix d n) := by
  have _ : LocallyCompactSpace (Matrix (Fin d) (Fin n) ℝ) :=
    (matrixHomeo d n).isClosedEmbedding.locallyCompactSpace
  exact (isOpen_fullRankMatrix d n).locallyCompactSpace

scoped instance instPolishSpaceFullRankMatrix : PolishSpace (FullRankMatrix d n) := by
  have _ : PolishSpace (Matrix (Fin d) (Fin n) ℝ) :=
    (matrixHomeo d n).isClosedEmbedding.polishSpace
  exact (isOpen_fullRankMatrix d n).polishSpace

/-- Left multiplication action of `PosDiagLowerTriangular d` on `FullRankMatrix d n`. -/
scoped instance instMulActionLtPosFullRankMatrix :
    MulAction (PosDiagLowerTriangular d) (FullRankMatrix d n) where
  smul L X := ltPosToGL d L • X
  one_smul X := by change ltPosToGL d 1 • X = X; simp
  mul_smul A B X := by
    change ltPosToGL d (A * B) • X = ltPosToGL d A • (ltPosToGL d B • X); rw [map_mul, mul_smul]

scoped instance instContinuousSMulLtPosFullRankMatrix :
    ContinuousSMul (PosDiagLowerTriangular d) (FullRankMatrix d n) where
  continuous_smul := Continuous.subtype_mk
    (((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).congr fun _ ↦ by simp [ltPosToGL_val]) _

private lemma isClosedEmbedding_ltPosToGL (d : ℕ) : IsClosedEmbedding (ltPosToGL d) := by
  have hcont : Continuous (ltPosToGL d) := Units.isInducing_embedProduct.continuous_iff.mpr <|
    Continuous.prodMk (continuous_subtype_val.congr fun L ↦ (ltPosToGL_val L).symm)
      (MulOpposite.continuous_op.comp <| (continuous_subtype_val.comp continuous_inv).congr
        fun L ↦ by simp)
  have hcomp : Units.val ∘ ltPosToGL d = Subtype.val := funext ltPosToGL_val
  have hind : IsInducing (ltPosToGL d) :=
    IsInducing.of_comp hcont Units.continuous_val
      (hcomp ▸ (⟨rfl⟩ : IsInducing (Subtype.val : PosDiagLowerTriangular d → _)))
  refine ⟨⟨hind, fun A B h ↦ Subtype.ext (by simpa [ltPosToGL_val] using congrArg Units.val h)⟩, ?_⟩
  have hrng : range (ltPosToGL d) = Units.val ⁻¹'
      ({M : Matrix (Fin d) (Fin d) ℝ | M.IsLowerTriangular} ∩ {M | ∀ i, 0 ≤ M i i}) := by
    ext g; constructor
    · rintro ⟨L, rfl⟩; simp only [mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, ltPosToGL_val]
      exact ⟨L.2.1, fun i ↦ (L.2.2 i).le⟩
    · rintro ⟨htri, hnn⟩
      have hdet : g.1.det ≠ 0 := (Matrix.isUnit_det_of_invertible g.1).ne_zero
      rw [Matrix.det_of_isLowerTriangular g.1 htri] at hdet
      exact ⟨⟨g.1, htri, fun i ↦ (hnn i).lt_of_ne'
        (Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i))⟩, Units.ext (ltPosToGL_val _)⟩
  rw [hrng]
  exact ((isClosed_setOfPred_blockTriangular (b := OrderDual.toDual)).inter
    Matrix.isClosed_setOfPred_nonneg_diag).preimage Units.continuous_val

scoped instance instProperSMulLtPosFullRankMatrix :
    ProperSMul (PosDiagLowerTriangular d) (FullRankMatrix d n) :=
  have _ : ProperSMul (GL (Fin d) ℝ) (FullRankMatrix d n) := properSMul_gl_fullRankMatrix d n
  properSMul_of_isClosedEmbedding (ltPosToGL d) (isClosedEmbedding_ltPosToGL d) (fun _ _ ↦ rfl)

private lemma gramPosDef (X : FullRankMatrix d n) : (X.1 * X.1ᵀ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simp [Matrix.IsHermitian], fun v hv ↦ ?_⟩
  have hq : star v ⬝ᵥ (X.1 * X.1ᵀ) *ᵥ v = ∑ j : Fin n, (X.1ᵀ *ᵥ v) j ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sq]
  rw [hq]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm fun h0 ↦ ?_)
  have hxv : X.1ᵀ *ᵥ v = 0 := funext fun j ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 j (Finset.mem_univ j)
  have hgx : (X.1 * X.1ᵀ) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hxv, Matrix.mulVec_zero]
  have hv0 := congrArg (fun w ↦ (X.1 * X.1ᵀ)⁻¹ *ᵥ w) hgx
  simp only [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (det_mul_transpose_ne_zero_of_rank_eq X.2).isUnit,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
  exact hv hv0

/-- Cholesky factor of `X * Xᵀ` in `LT⁺(d)` for a full-row-rank `d × n` real matrix `X`. -/
def ltPosGramCholesky (X : FullRankMatrix d n) : PosDiagLowerTriangular d :=
  cholesky ⟨⟨X.1 * X.1ᵀ, (gramPosDef X).1⟩, gramPosDef X⟩

private lemma ltPosGramCholesky_smul (L : PosDiagLowerTriangular d) (X : FullRankMatrix d n) :
    ltPosGramCholesky (L • X) = L * ltPosGramCholesky X := by
  refine Subtype.ext <| (ltPosGramCholesky (L • X)).2.1.eq_of_mul_transpose_self_eq
    (L * ltPosGramCholesky X).2.1 (ltPosGramCholesky (L • X)).2.2 (L * ltPosGramCholesky X).2.2 ?_
  unfold ltPosGramCholesky
  rw [cholesky_mul_transpose, coe_mul_ltPos, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cholesky _).1, cholesky_mul_transpose]
  change (ltPosToGL d L • X).1 * (ltPosToGL d L • X).1ᵀ = _
  rw [gl_smul_fullRankMatrix_val, ltPosToGL_val, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- Maximal invariant `X ↦ C(X * Xᵀ)⁻¹ * X` for the `LT⁺(d)` action on `FullRankMatrix d n`. -/
def ltPosMatrixMaxInv (X : FullRankMatrix d n) : Matrix (Fin d) (Fin n) ℝ :=
  (ltPosGramCholesky X)⁻¹.1 * X.1

private lemma continuous_ltPosMatrixMaxInv : Continuous (ltPosMatrixMaxInv (d := d) (n := n)) :=
  (continuous_subtype_val.comp (continuous_inv.comp (continuous_cholesky.comp
    (Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.matrix_mul
      continuous_subtype_val.matrix_transpose) _) _)))).matrix_mul continuous_subtype_val

/-- Matrix-normal law with independent columns `N(δ, I_d)` on `Matrix (Fin d) (Fin n) ℝ`. -/
def ltPosGaussianMatrixMeasure (δ : Fin d → ℝ) : Measure (Matrix (Fin d) (Fin n) ℝ) :=
  (Measure.pi fun p : (_ : Fin d) × Fin n ↦ gaussianReal (δ p.1) 1).map
    ((MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : Fin n) ↦ ℝ)).trans
      (Matrix.ofMeasurableEquiv (Fin d) (Fin n) ℝ))

scoped instance instIsProbabilityMeasureLtPosGaussian (δ : Fin d → ℝ) :
    IsProbabilityMeasure (ltPosGaussianMatrixMeasure (n := n) δ) := ⟨by
  rw [ltPosGaussianMatrixMeasure, Measure.map_apply (MeasurableEquiv.measurable _)
    MeasurableSet.univ, preimage_univ, measure_univ]⟩

private def matEquiv (d n : ℕ) : ((_ : Fin d) × Fin n → ℝ) ≃ᵐ Matrix (Fin d) (Fin n) ℝ :=
  (MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : Fin n) ↦ ℝ)).trans
    (Matrix.ofMeasurableEquiv (Fin d) (Fin n) ℝ)

private lemma map_volume_matEquiv (d n : ℕ) :
    (volume : Measure ((_ : Fin d) × Fin n → ℝ)).map (matEquiv d n) = volume := by
  rw [show (matEquiv d n : _ → _) = Matrix.ofMeasurableEquiv (Fin d) (Fin n) ℝ ∘
      MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : Fin n) ↦ ℝ) from rfl,
    ← Measure.map_map (Matrix.ofMeasurableEquiv (Fin d) (Fin n) ℝ).measurable
      (MeasurableEquiv.piCurry _).measurable, volume_pi,
    (TauCeti.measurePreserving_piCurry (fun _ _ ↦ (volume : Measure ℝ))).map_eq]
  simp only [← volume_pi]
  exact (Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin n) ℝ).map_eq

private lemma volume_fullRankMatrix_compl_eq_zero (hdn : d < n) :
    (volume : Measure (Matrix (Fin d) (Fin n) ℝ)) {X | X.rank = d}ᶜ = 0 := by
  let p : MvPolynomial (Fin d × Fin n) ℝ :=
    (Matrix.of fun i j : Fin d ↦ MvPolynomial.X (i, Fin.castLT j (lt_trans j.2 hdn))).det
  have heval : ∀ X : Matrix (Fin d) (Fin n) ℝ, MvPolynomial.eval (Function.uncurry X) p =
      (Matrix.of fun i j : Fin d ↦ X i (Fin.castLT j (lt_trans j.2 hdn))).det := fun X ↦ by
    simp only [p, RingHom.map_det]; congr 1; ext i j; simp [Matrix.map_apply, Function.uncurry]
  have hp_ne : p ≠ 0 := MvPolynomial.ne_zero_of_exists_eval_ne_zero
    ⟨Function.uncurry (Matrix.of fun (i : Fin d) (j : Fin n) ↦ if j.1 = i.1 then (1 : ℝ) else 0),
     by
      rw [heval]
      have h1 : (Matrix.of fun i j : Fin d ↦
          (Matrix.of fun (i : Fin d) (j : Fin n) ↦ if j.1 = i.1 then (1 : ℝ) else 0) i
            (Fin.castLT j (lt_trans j.2 hdn))) = 1 := by
        ext i j; simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
      rw [h1, Matrix.det_one]; exact one_ne_zero⟩
  refine measure_mono_null (fun X hX ↦ ?_) (MvPolynomial.volume_matrix_setOf_eval_eq_zero hp_ne)
  rw [Set.mem_ofPred_eq, heval]; by_contra hdet
  have hsurj : X.mulVec.Surjective := fun v ↦ by
    let A : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j : Fin d ↦ X i (Fin.castLT j (lt_trans j.2 hdn))
    let w : Fin n → ℝ := fun j ↦ if h : j.1 < d then (A⁻¹ *ᵥ v) ⟨j.1, h⟩ else 0
    refine ⟨w, funext fun i ↦ ?_⟩
    have hsum : (X *ᵥ w) i = (A *ᵥ (A⁻¹ *ᵥ v)) i := by
      change ∑ j : Fin n, X i j * w j = ∑ k : Fin d, A i k * (A⁻¹ *ᵥ v) k
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < d), X i j * w j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [w, (Finset.mem_filter.mp hj).2]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < d),
        hzero, add_zero]
      exact Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨Fin.castLT k (lt_trans k.2 hdn), Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
          Fin.ext rfl⟩)
        (fun j hj ↦ by have hj' : j.1 < d := (Finset.mem_filter.mp hj).2; simp [A, w, hj'])
    rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  exact hX (by simpa [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj)

/-- Restricted matrix-normal law on `FullRankMatrix d n` (`d < n`). -/
def ltPosRestrictedGaussian (δ : Fin d → ℝ) : Measure (FullRankMatrix d n) :=
  (ltPosGaussianMatrixMeasure δ).comap Subtype.val

private lemma ltPosGaussian_compl_null (hdn : d < n) (δ : Fin d → ℝ) :
    ltPosGaussianMatrixMeasure (n := n) δ {X | X.rank = d}ᶜ = 0 := by
  obtain ⟨_, h1v, _, _, _⟩ := pi_gaussianReal_one_properties
    (fun _ : (_ : Fin d) × Fin n ↦ (0 : ℝ)) (fun p : (_ : Fin d) × Fin n ↦ δ p.1)
  have hac : ltPosGaussianMatrixMeasure (n := n) δ ≪ volume := by
    rw [ltPosGaussianMatrixMeasure]
    exact map_volume_matEquiv d n ▸ h1v.map (matEquiv d n).measurable
  exact hac (volume_fullRankMatrix_compl_eq_zero hdn)

/-- `ltPosRestrictedGaussian δ` is a probability measure whenever `d < n`. -/
lemma isProbabilityMeasure_ltPosRestricted (hdn : d < n) (δ : Fin d → ℝ) :
    IsProbabilityMeasure (ltPosRestrictedGaussian (n := n) δ) :=
  isProb_comap_sub (isOpen_fullRankMatrix d n).measurableSet (ltPosGaussian_compl_null hdn δ)

/-- **Concrete Application 2 (Lower-triangular Gaussian mean test under `LT⁺(d)`)**: for `d < n`
and `δ : Fin d → ℝ`, the `LT⁺(d)` action on `FullRankMatrix d n` with maximal invariant
`ltPosMatrixMaxInv` satisfies every hypothesis of `main_theorem_kl_inf_eq`, `main_corollary_grow`,
and `also_regrow_of_moment`, with strictly positive growth `0 < growObjective` whenever `δ ≠ 0`. -/
theorem ltPosGaussian_main_theorem_grow_regrow (hdn : d < n) (δ : Fin d → ℝ) :
    let _ : IsProbabilityMeasure (ltPosRestrictedGaussian (n := n) 0) :=
      isProbabilityMeasure_ltPosRestricted hdn 0
    let _ : IsProbabilityMeasure (ltPosRestrictedGaussian (n := n) δ) :=
      isProbabilityMeasure_ltPosRestricted hdn δ
    let κ₀ : Kernel (PosDiagLowerTriangular d) (FullRankMatrix d n) :=
      actionKernel (PosDiagLowerTriangular d) (ltPosRestrictedGaussian 0)
    let κ₁ : Kernel (PosDiagLowerTriangular d) (FullRankMatrix d n) :=
      actionKernel (PosDiagLowerTriangular d) (ltPosRestrictedGaussian δ)
    let Tstar : FullRankMatrix d n → ℝ := fun X ↦
      (((κ₁ 1).map ltPosMatrixMaxInv).rnDeriv ((κ₀ 1).map ltPosMatrixMaxInv)
        (ltPosMatrixMaxInv X)).toReal
    let lam : Measure (PosDiagLowerTriangular d) := Measure.haar
    ((⨅ (π₀ : Measure (PosDiagLowerTriangular d)) (_ : IsProbabilityMeasure π₀)
      (π₁ : Measure (PosDiagLowerTriangular d)) (_ : IsProbabilityMeasure π₁),
        klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
      klDiv ((κ₁ 1).map ltPosMatrixMaxInv) ((κ₀ 1).map ltPosMatrixMaxInv)) ∧
    (∃ J K L : ℕ → Set (PosDiagLowerTriangular d),
      (∀ i, IsProbabilityMeasure (normalizedRestriction lam.inv (J i * K i * L i))) ∧
      Tendsto (fun i ↦ klDiv (mixtureMeasure κ₁ (normalizedRestriction lam.inv (J i * K i * L i)))
        (mixtureMeasure κ₀ (normalizedRestriction lam.inv (J i * K i * L i))))
        atTop (𝓝 (klDiv ((κ₁ 1).map ltPosMatrixMaxInv) ((κ₀ 1).map ltPosMatrixMaxInv)))) ∧
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ IsRelGrowEStatistic κ₀ κ₁ Tstar ∧
    growObjective κ₁ Tstar =
      (klDiv ((κ₁ 1).map ltPosMatrixMaxInv) ((κ₀ 1).map ltPosMatrixMaxInv)).toReal ∧
    (δ ≠ 0 → 0 < growObjective κ₁ Tstar) := by
  intro _ _ κ₀ κ₁ Tstar lam
  obtain ⟨h0v, h1v, hv0, h10, hmom_pi⟩ := pi_gaussianReal_one_properties
    (fun _ : (_ : Fin d) × Fin n ↦ (0 : ℝ)) (fun p : (_ : Fin d) × Fin n ↦ δ p.1)
  have h0v_m : ltPosGaussianMatrixMeasure (d := d) (n := n) 0 ≪ volume := by
    rw [ltPosGaussianMatrixMeasure]
    exact map_volume_matEquiv d n ▸ h0v.map (matEquiv d n).measurable
  have h1v_m : ltPosGaussianMatrixMeasure (d := d) (n := n) δ ≪ volume := by
    rw [ltPosGaussianMatrixMeasure]
    exact map_volume_matEquiv d n ▸ h1v.map (matEquiv d n).measurable
  have hv0_m : volume ≪ ltPosGaussianMatrixMeasure (d := d) (n := n) 0 := by
    rw [ltPosGaussianMatrixMeasure]
    exact map_volume_matEquiv d n ▸ hv0.map (matEquiv d n).measurable
  have h10_m : ltPosGaussianMatrixMeasure (d := d) (n := n) δ ≪
      ltPosGaussianMatrixMeasure 0 := by
    rw [ltPosGaussianMatrixMeasure, ltPosGaussianMatrixMeasure]
    exact h10.map (matEquiv d n).measurable
  have hfree : IsFreeAction (PosDiagLowerTriangular d) (FullRankMatrix d n) := fun L X hLX ↦
    Subtype.ext <| by
      simpa [ltPosToGL_val] using
        congrArg Units.val (isFreeAction_gl_fullRankMatrix d n (ltPosToGL d L) X hLX)
  have hm_meas : Measurable (ltPosMatrixMaxInv (d := d) (n := n)) :=
    continuous_ltPosMatrixMaxInv.measurable
  have hm_max : IsMaximalInvariant (PosDiagLowerTriangular d)
      (ltPosMatrixMaxInv (d := d) (n := n)) := ⟨fun L X ↦ by
    simp only [ltPosMatrixMaxInv, ltPosGramCholesky_smul, mul_inv_rev, coe_mul_ltPos]
    change (ltPosGramCholesky X)⁻¹.1 * L⁻¹.1 * (ltPosToGL d L • X).1 = _
    rw [gl_smul_fullRankMatrix_val, ltPosToGL_val, Matrix.mul_assoc,
      ← Matrix.mul_assoc L⁻¹.1 L.1 X.1, ← coe_mul_ltPos, inv_mul_cancel, coe_one_ltPos,
      Matrix.one_mul], fun X Y hXY ↦
    ⟨ltPosGramCholesky Y * (ltPosGramCholesky X)⁻¹, Subtype.ext <| by
      change (ltPosToGL d (ltPosGramCholesky Y * (ltPosGramCholesky X)⁻¹) • X).1 = Y.1
      rw [gl_smul_fullRankMatrix_val, ltPosToGL_val, coe_mul_ltPos, Matrix.mul_assoc,
        show (ltPosGramCholesky X)⁻¹.1 * X.1 = ltPosMatrixMaxInv X from rfl, hXY, ltPosMatrixMaxInv,
        ← Matrix.mul_assoc, ← coe_mul_ltPos, mul_inv_cancel, coe_one_ltPos, Matrix.one_mul]⟩⟩
  let χ : PosDiagLowerTriangular d →* ℝ≥0 := (glLebesgueMultiplier d n).comp (ltPosToGL d)
  have hχ_meas : Measurable χ := by
    have hEq : (χ : PosDiagLowerTriangular d → ℝ≥0) = fun L ↦ (Real.toNNReal |L.1.det|) ^ n :=
      funext fun L ↦ by simp [χ, glLebesgueMultiplier_apply, ltPosToGL_val]
    rw [hEq]
    exact (continuous_subtype_val.matrix_det.abs.measurable.real_toNNReal).pow_const n
  let _ : MulAction (PosDiagLowerTriangular d) (Matrix (Fin d) (Fin n) ℝ) :=
    { smul := fun L X ↦ ltPosToGL d L • X, one_smul := fun X ↦ by change ltPosToGL d 1 • X = X; simp
      mul_smul := fun A B X ↦ by
        change ltPosToGL d (A * B) • X = ltPosToGL d A • (ltPosToGL d B • X)
        rw [map_mul, mul_smul] }
  have _ : ContinuousConstSMul (PosDiagLowerTriangular d) (Matrix (Fin d) (Fin n) ℝ) :=
    ⟨fun L ↦ (continuous_const.matrix_mul continuous_id).congr fun _ ↦ rfl⟩
  let μ : Measure (FullRankMatrix d n) :=
    (volume : Measure (Matrix (Fin d) (Fin n) ℝ)).comap Subtype.val
  have _ : SigmaFinite μ := sigmaFinite_comap_sub (isOpen_fullRankMatrix d n).measurableSet volume
  have hμ_rel : IsRelativelyLeftInvariantMeasure (PosDiagLowerTriangular d) μ χ :=
    isRelLeftInv_comap_sub (isOpen_fullRankMatrix d n) (fun L X hX ↦ by
      change ((ltPosToGL d L : Matrix (Fin d) (Fin d) ℝ) * X).rank = d
      rw [ltPosToGL_val, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_ltPos L), hX])
      (fun _ _ ↦ rfl) (fun L ↦ isRelativelyLeftInvariantMeasure_volume_gl d n (ltPosToGL d L))
  have hdom₀ : κ₀ 1 ≪ μ := by
    rw [actionKernel_one]; exact ac_comap_sub (isOpen_fullRankMatrix d n).measurableSet h0v_m
  have hdom₁ : κ₁ 1 ≪ μ := by
    rw [actionKernel_one]; exact ac_comap_sub (isOpen_fullRankMatrix d n).measurableSet h1v_m
  have hQP : κ₁ 1 ≪ κ₀ 1 := by
    rw [actionKernel_one, actionKernel_one]
    exact ac_comap_sub (isOpen_fullRankMatrix d n).measurableSet h10_m
  have hmom_mat : Integrable (fun X ↦ |llr (ltPosGaussianMatrixMeasure (n := n) δ)
      (ltPosGaussianMatrixMeasure 0) X| ^ (1 + (1 : ℝ))) (ltPosGaussianMatrixMeasure δ) := by
    let f : Matrix (Fin d) (Fin n) ℝ → ℝ := fun X ↦
      |llr ((Measure.pi fun p : (_ : Fin d) × Fin n ↦
          gaussianReal (δ p.1) 1).map (matEquiv d n))
        ((Measure.pi fun p : (_ : Fin d) × Fin n ↦
          gaussianReal (0 : ℝ) 1).map (matEquiv d n)) X| ^ (1 + (1 : ℝ))
    have hf : AEStronglyMeasurable f ((Measure.pi fun p : (_ : Fin d) × Fin n ↦
        gaussianReal (δ p.1) 1).map (matEquiv d n)) :=
      ((continuous_abs.measurable.comp (measurable_llr _ _)).pow_const _).aestronglyMeasurable
    change Integrable f ((Measure.pi fun p : (_ : Fin d) × Fin n ↦
        gaussianReal (δ p.1) 1).map (matEquiv d n))
    rw [integrable_map_measure hf (matEquiv d n).measurable.aemeasurable]
    exact hmom_pi.congr <| Filter.Eventually.mono
      (h10.ae_le ((matEquiv d n).measurableEmbedding.rnDeriv_map
        (Measure.pi fun p : (_ : Fin d) × Fin n ↦ gaussianReal (δ p.1) 1)
        (Measure.pi fun p : (_ : Fin d) × Fin n ↦ gaussianReal (0 : ℝ) 1)))
      fun x hx ↦ by
        simp only [f, Function.comp_apply, llr_def]
        exact congrArg (fun r : ℝ≥0∞ ↦ |Real.log r.toReal| ^ (1 + (1 : ℝ))) hx.symm
  have hmomX : Integrable (fun X ↦ |llr (κ₁ 1) (κ₀ 1) X| ^ (1 + (1 : ℝ))) (κ₁ 1) := by
    rw [actionKernel_one, actionKernel_one]
    exact integrable_llr_rpow_comap_sub (isOpen_fullRankMatrix d n).measurableSet
      (ltPosGaussian_compl_null hdn δ) (ltPosGaussian_compl_null hdn 0) h10_m hmom_mat
  have hmomM := integrable_abs_llr_map_rpow hQP hm_meas zero_lt_one hmomX
  have _ : PolishSpace (Matrix (Fin d) (Fin n) ℝ) := (matrixHomeo d n).isClosedEmbedding.polishSpace
  obtain ⟨hinf, hseq⟩ := main_theorem_kl_inf_eq hfree hm_meas hm_max
    (isGroupInvariantKernel_actionKernel _ _) (isGroupInvariantKernel_actionKernel _ _)
    hχ_meas hμ_rel hdom₀ hdom₁ hQP zero_lt_one hmomX hmomM
  obtain ⟨_, hgrow, hregrow, hobj⟩ := also_regrow_of_moment hfree hm_meas hm_max
    (isGroupInvariantKernel_actionKernel _ _) (isGroupInvariantKernel_actionKernel _ _)
    hχ_meas hμ_rel hdom₀ hdom₁ hQP zero_lt_one hmomX hmomM
  refine ⟨hinf, hseq, hgrow, hregrow, hobj, fun hδ ↦ ?_⟩
  set D : ℝ := ∑ i : Fin d, δ i ^ 2
  have hD_pos : 0 < D := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hδ
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le d) hdn)
  set c₀ : ℝ := (n : ℝ) / 4 * D; have hc₀ : 0 < c₀ := by positivity
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp <|
    ((continuousAt_id (x := (1 : ℝ)).pow (d * n)).inv₀ (by norm_num)).eventually
      ((isOpen_Iio (a := Real.exp c₀)).mem_nhds (by simpa using Real.one_lt_exp_iff.mpr hc₀))
  set s : ℝ := 1 - min (1 / 2) (r / 2)
  have hs0 : 0 < s := by linarith [min_le_left (1 / 2 : ℝ) (r / 2)]
  have hs1 : s < 1 := by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hr0)]
  have hs_lt : (s ^ (d * n))⁻¹ < Real.exp c₀ := hr <| by
    rw [Real.dist_eq, show s - 1 = -min (1 / 2) (r / 2) by ring, abs_neg,
      abs_of_pos (lt_min (by norm_num) (half_pos hr0))]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr0)
  set t : ℝ := 1 - s ^ 2; have ht0 : 0 < t := sub_pos.mpr (by nlinarith)
  set η2 : ℝ := (n : ℝ) * t / 2; have hη2 : 0 < η2 := by positivity
  let S_inv : Set (Matrix (Fin d) (Fin n) ℝ) := {Y | ∑ i : Fin d, (∑ j : Fin n, Y i j) ^ 2 < η2}
  have hS_open : IsOpen S_inv := isOpen_lt (by fun_prop) continuous_const
  let E : Set (Matrix (Fin d) (Fin n) ℝ) := Subtype.val '' (ltPosMatrixMaxInv ⁻¹' S_inv)
  have hE_open : IsOpen E := (isOpen_fullRankMatrix d n).isOpenMap_subtype_val _
    (hS_open.preimage continuous_ltPosMatrixMaxInv)
  have hE_ne : E.Nonempty := by
    let X₀ : Matrix (Fin d) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if j.1 = i.1 then 1 else if j.1 = d then -1 else 0
    have hX₀_rk : X₀.rank = d := by
      have hsurj : X₀.mulVec.Surjective := fun v ↦
        ⟨fun j ↦ if h : j.1 < d then v ⟨j.1, h⟩ else 0, funext fun i ↦ by
          simp only [Matrix.mulVec, dotProduct, X₀, Matrix.of_apply]
          rw [Finset.sum_eq_single ⟨i.1, lt_trans i.2 hdn⟩]
          · simp [i.2]
          · intro j _ hj; by_cases h1 : j.1 < d
            · simp [show j.1 ≠ i.1 from fun h ↦ hj (Fin.ext h), h1.ne]
            · simp [h1]
          · exact fun h ↦ absurd (Finset.mem_univ _) h⟩
      simpa [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
    have hX₀_row : ∀ i : Fin d, ∑ j : Fin n, X₀ i j = 0 := fun i ↦ by
      let j₁ : Fin n := ⟨i.1, lt_trans i.2 hdn⟩; let j₂ : Fin n := ⟨d, hdn⟩
      have hj12 : j₁ ≠ j₂ := fun h ↦ (congrArg Fin.val h ▸ i.2.ne) rfl
      rw [Finset.sum_eq_add j₁ j₂ hj12 (fun j _ ⟨hj1, hj2⟩ ↦ by
        simp [X₀, show j.1 ≠ i.1 from fun h ↦ hj1 (Fin.ext h),
          show j.1 ≠ d from fun h ↦ hj2 (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [X₀, j₁, j₂, i.2.ne']
    have hX₀_in : (⟨X₀, hX₀_rk⟩ : FullRankMatrix d n) ∈ ltPosMatrixMaxInv ⁻¹' S_inv := by
      change ∑ i : Fin d, (∑ j : Fin n, ((ltPosGramCholesky ⟨X₀, hX₀_rk⟩)⁻¹.1 * X₀) i j) ^ 2 < η2
      have hrow0 : ∀ i, ∑ j : Fin n, ((ltPosGramCholesky ⟨X₀, hX₀_rk⟩)⁻¹.1 * X₀) i j = 0 :=
        fun i ↦ by
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hX₀_row, mul_zero, Finset.sum_const_zero]
      simp_rw [hrow0]
      simpa using hη2
    exact ⟨X₀, ⟨⟨X₀, hX₀_rk⟩, hX₀_in, rfl⟩⟩
  have hne_map : (κ₁ 1).map ltPosMatrixMaxInv ≠ (κ₀ 1).map ltPosMatrixMaxInv := by
    intro heq
    have hEqE : ltPosGaussianMatrixMeasure (n := n) δ E = ltPosGaussianMatrixMeasure 0 E := by
      have heval : ∀ (γ : Fin d → ℝ) [IsProbabilityMeasure (ltPosRestrictedGaussian (n := n) γ)],
          ((actionKernel (PosDiagLowerTriangular d)
            (ltPosRestrictedGaussian (n := n) γ)) 1).map ltPosMatrixMaxInv S_inv =
          ltPosGaussianMatrixMeasure γ E := fun γ _ ↦ by
        rw [actionKernel_one, Measure.map_apply hm_meas hS_open.measurableSet,
          ltPosRestrictedGaussian]
        exact (measurableEmbedding_subtypeVal (isOpen_fullRankMatrix d n).measurableSet).comap_apply
          (ltPosGaussianMatrixMeasure γ) (ltPosMatrixMaxInv ⁻¹' S_inv)
      have hS := congrArg (fun ν : Measure (Matrix (Fin d) (Fin n) ℝ) ↦ ν S_inv) heq
      rwa [heval δ, heval 0] at hS
    let p₀ : Matrix (Fin d) (Fin n) ℝ → ℝ≥0∞ :=
      fun X ↦ ∏ p : (_ : Fin d) × Fin n, gaussianPDF 0 1 (X p.1 p.2)
    let p₁ : Matrix (Fin d) (Fin n) ℝ → ℝ≥0∞ :=
      fun X ↦ ∏ p : (_ : Fin d) × Fin n, gaussianPDF (δ p.1) 1 (X p.1 p.2)
    have hmp : ∀ γ : Fin d → ℝ, Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦
        ∏ p : (_ : Fin d) × Fin n, gaussianPDF (γ p.1) 1 (X p.1 p.2)) := fun γ ↦
      Finset.measurable_prod _ fun p _ ↦
        (measurable_gaussianPDF _ _).comp ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
    have hwd : ∀ γ : Fin d → ℝ, ltPosGaussianMatrixMeasure (n := n) γ =
        volume.withDensity (fun X ↦ ∏ p : (_ : Fin d) × Fin n, gaussianPDF (γ p.1) 1 (X p.1 p.2)) :=
      fun γ ↦ Measure.ext fun s hs ↦ by
        change ((Measure.pi fun p : (_ : Fin d) × Fin n ↦ gaussianReal (γ p.1) 1).map
          (matEquiv d n)) s = _
        rw [pi_gaussianReal_one_withDensity, Measure.map_apply (matEquiv d n).measurable hs,
          withDensity_apply _ ((matEquiv d n).measurable hs), withDensity_apply _ hs,
          ← map_volume_matEquiv d n, setLIntegral_map hs (hmp γ) (matEquiv d n).measurable]; rfl
    have hp_bound : ∀ X ∈ E, p₁ X ≤ ENNReal.ofReal (Real.exp (-c₀)) * p₀ (s • X) := by
      rintro X ⟨Xf, hXf, rfl⟩
      set C := ltPosGramCholesky Xf; set Y := ltPosMatrixMaxInv Xf
      have hX_eq : Xf.1 = C.1 * Y := by
        simp only [Y, C, ltPosMatrixMaxInv, ← Matrix.mul_assoc, ← coe_mul_ltPos, mul_inv_cancel,
          coe_one_ltPos, Matrix.one_mul]
      set w : Fin d → ℝ := fun k ↦ ∑ j : Fin n, Y k j
      have hrow_eq : ∀ i, ∑ j : Fin n, Xf.1 i j = ∑ k : Fin d, C.1 i k * w k := fun i ↦ by
        simp_rw [hX_eq, Matrix.mul_apply, w, Finset.mul_sum]; rw [Finset.sum_comm]
      have htr : ∑ i : Fin d, ∑ k : Fin d, C.1 i k ^ 2 =
          ∑ i : Fin d, ∑ j : Fin n, Xf.1 i j ^ 2 := by
        dsimp only [C, ltPosGramCholesky]
        simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq] using
          congrArg Matrix.trace (cholesky_mul_transpose ⟨⟨Xf.1 * Xf.1ᵀ, (gramPosDef Xf).1⟩,
            gramPosDef Xf⟩)
      set b : ℝ := ∑ i : Fin d, ∑ j : Fin n, Xf.1 i j ^ 2
      set Lx : ℝ := ∑ i : Fin d, δ i * (∑ j : Fin n, Xf.1 i j)
      have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ha_le : (∑ i : Fin d, (∑ j : Fin n, Xf.1 i j) ^ 2) ≤ b * η2 := by
        have hcs : (∑ i : Fin d, (∑ j : Fin n, Xf.1 i j) ^ 2) ≤
            (∑ i : Fin d, ∑ k : Fin d, C.1 i k ^ 2) * (∑ k : Fin d, w k ^ 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hrow_eq i]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C.1 i) w
        rw [htr] at hcs; exact hcs.trans (mul_le_mul_of_nonneg_left (le_of_lt hXf) hb0)
      have hLx_sq : Lx ^ 2 ≤ D * (b * η2) :=
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ δ (fun i ↦ ∑ j : Fin n, Xf.1 i j)).trans
          (mul_le_mul_of_nonneg_left ha_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hLx_le : Lx ≤ (t / 2) * b + D * η2 / (2 * t) := by
        have hrhs : 0 ≤ t ^ 2 * b + D * η2 := by positivity
        have h2t : 2 * t * Lx ≤ t ^ 2 * b + D * η2 := by
          have h4 : (2 * t * Lx) ^ 2 ≤ 4 * t ^ 2 * (D * (b * η2)) := by
            have := mul_le_mul_of_nonneg_left hLx_sq (show 0 ≤ 4 * t ^ 2 by positivity)
            linarith
          have hsq : (2 * t * Lx) ^ 2 ≤ (t ^ 2 * b + D * η2) ^ 2 := by
            nlinarith [sq_nonneg (t ^ 2 * b - D * η2), h4]
          linarith [(abs_le_of_sq_le_sq' hsq hrhs).2, le_abs_self (2 * t * Lx)]
        have hdiv_eq : (t ^ 2 * b + D * η2) / (2 * t) = (t / 2) * b + D * η2 / (2 * t) := by
          field_simp [ht0.ne']
        linarith [(le_div_iff₀ (by positivity : 0 < 2 * t)).mpr
          (by linarith : Lx * (2 * t) ≤ t ^ 2 * b + D * η2)]
      have hexp_ineq : -(∑ p : (_ : Fin d) × Fin n, (Xf.1 p.1 p.2 - δ p.1) ^ 2) / 2 ≤
          -c₀ + -(∑ p : (_ : Fin d) × Fin n, (s * Xf.1 p.1 p.2) ^ 2) / 2 := by
        have h1 : ∑ p : (_ : Fin d) × Fin n, (Xf.1 p.1 p.2 - δ p.1) ^ 2 =
            b - 2 * Lx + (n : ℝ) * D := by
          rw [Fintype.sum_sigma]
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
            b, Lx, D]
          have : ∑ x : Fin d, (2 * ∑ y : Fin n, Xf.1 x y) * δ x =
              2 * ∑ x : Fin d, δ x * ∑ y : Fin n, Xf.1 x y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [this]
        have h2 : ∑ p : (_ : Fin d) × Fin n, (s * Xf.1 p.1 p.2) ^ 2 = s ^ 2 * b := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hη_simp : D * η2 / (2 * t) = (n : ℝ) / 4 * D := by
          simp only [η2]; field_simp [ht0.ne']; ring
        rw [h1, h2]
        have ht_def : t = 1 - s ^ 2 := rfl
        have hc₀_def : c₀ = (n : ℝ) / 4 * D := rfl
        nlinarith [hLx_le, hη_simp, ht_def, hc₀_def]
      have hprod_eq : ∀ (γ : Fin d → ℝ) (M : Matrix (Fin d) (Fin n) ℝ),
          (∏ p : (_ : Fin d) × Fin n, gaussianPDF (γ p.1) 1 (M p.1 p.2)) =
            ENNReal.ofReal ((√(2 * π))⁻¹ ^ (d * n) *
              Real.exp (-(∑ p : (_ : Fin d) × Fin n, (M p.1 p.2 - γ p.1) ^ 2) / 2)) :=
        fun γ M ↦ by
          simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]; congr 1
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_sigma,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
            ← Real.exp_sum]
          congr 2; rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [show p₁ Xf.1 = _ from hprod_eq δ Xf.1, show p₀ (s • Xf.1) = _ from hprod_eq 0 (s • Xf.1),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ineq) (by positivity)
    let g_s : GL (Fin d) ℝ := Units.mkOfMulEqOne (s • 1) (s⁻¹ • 1) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, mul_one])
    have hgs_smul : ∀ X : Matrix (Fin d) (Fin n) ℝ, g_s • X = s • X := fun X ↦ by
      rw [gl_smul_matrix_def]
      change (s • (1 : Matrix (Fin d) (Fin d) ℝ)) * X = s • X
      rw [Matrix.smul_mul, Matrix.one_mul]
    have hgs_pre : (g_s • ·) ⁻¹' E = E := by
      let L_s : PosDiagLowerTriangular d := ⟨s • 1, fun i j hij ↦ by
        have hne : i ≠ j := ne_of_lt (show i < j from hij)
        simp [hne], fun i ↦ by simp [hs0]⟩
      ext X; simp only [mem_preimage, hgs_smul]
      constructor
      · rintro ⟨Yf, hYf, hY⟩
        have hX_rk : X.rank = d := by
          have : (L_s⁻¹.1 * (s • X)).rank = d := by
            rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_ltPos L_s⁻¹), ← hY, Yf.2]
          have hinv : L_s⁻¹.1 * (s • X) = X := by
            have hLsX : s • X = L_s.1 * X := by
              change s • X = (s • (1 : Matrix (Fin d) (Fin d) ℝ)) * X
              rw [Matrix.smul_mul, Matrix.one_mul]
            rw [hLsX, ← Matrix.mul_assoc, ← coe_mul_ltPos, inv_mul_cancel, coe_one_ltPos,
              Matrix.one_mul]
          rwa [hinv] at this
        refine ⟨⟨X, hX_rk⟩, ?_, rfl⟩
        have hEq : L_s • (⟨X, hX_rk⟩ : FullRankMatrix d n) = Yf := Subtype.ext <| by
          change (ltPosToGL d L_s • (⟨X, hX_rk⟩ : FullRankMatrix d n)).1 = Yf.1
          rw [gl_smul_fullRankMatrix_val, ltPosToGL_val]
          change (s • (1 : Matrix (Fin d) (Fin d) ℝ)) * X = Yf.1
          rw [Matrix.smul_mul, Matrix.one_mul]; exact hY.symm
        change ltPosMatrixMaxInv ⟨X, hX_rk⟩ ∈ S_inv; rw [← hm_max.1 L_s ⟨X, hX_rk⟩, hEq]; exact hYf
      · rintro ⟨Xf, hXf, rfl⟩
        refine ⟨L_s • Xf, by change ltPosMatrixMaxInv (L_s • Xf) ∈ S_inv; rwa [hm_max.1 L_s Xf], ?_⟩
        change (ltPosToGL d L_s • Xf).1 = s • Xf.1
        rw [gl_smul_fullRankMatrix_val, ltPosToGL_val]
        change (s • (1 : Matrix (Fin d) (Fin d) ℝ)) * Xf.1 = s • Xf.1
        rw [Matrix.smul_mul, Matrix.one_mul]
    have hle : ltPosGaussianMatrixMeasure (n := n) δ E ≤
        ENNReal.ofReal (Real.exp (-c₀) * (s ^ (d * n))⁻¹) * ltPosGaussianMatrixMeasure 0 E := by
      rw [hwd δ, hwd 0, withDensity_apply _ hE_open.measurableSet,
        withDensity_apply _ hE_open.measurableSet, ENNReal.ofReal_mul (Real.exp_nonneg _),
        mul_assoc]
      have h1 : ∫⁻ X in E, p₁ X ∂volume ≤
          ENNReal.ofReal (Real.exp (-c₀)) * ∫⁻ X in E, p₀ (g_s • X) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono_ae ((ae_restrict_iff' hE_open.measurableSet).mpr
          (.of_forall fun X hX ↦ by rw [hgs_smul]; exact hp_bound X hX))
      have h2 : ∫⁻ X in E, p₀ (g_s • X) ∂volume =
          ENNReal.ofReal (s ^ (d * n))⁻¹ * ∫⁻ Y in E, p₀ Y ∂volume := by
        have hmp0 : Measurable p₀ := hmp 0
        nth_rw 1 [← hgs_pre]
        rw [← setLIntegral_map hE_open.measurableSet hmp0
            (continuous_const_smul g_s).measurable,
          isRelativelyLeftInvariantMeasure_volume_gl d n g_s, Measure.restrict_smul,
          lintegral_smul_measure]
        congr 1
        have hdet : ((g_s : Matrix (Fin d) (Fin d) ℝ).det) = s ^ d := by
          change (s • (1 : Matrix (Fin d) (Fin d) ℝ)).det = s ^ d; simp
        rw [glLebesgueMultiplier_apply, hdet, abs_of_pos (pow_pos hs0 d), ENNReal.coe_pow,
          ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (pow_nonneg hs0.le d),
          ← ENNReal.ofReal_pow (pow_nonneg hs0.le d), ← pow_mul,
          ENNReal.ofReal_inv_of_pos (pow_pos hs0 (d * n))]
      exact h1.trans (by rw [h2]; rfl)
    have _ : (volume : Measure (Matrix (Fin d) (Fin n) ℝ)).IsOpenPosMeasure :=
      ⟨fun U hU hne ↦ by
        rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin n) ℝ).map_eq,
          Measure.map_apply (Matrix.ofMeasurableEquiv (Fin d) (Fin n) ℝ).measurable
            hU.measurableSet]
        have hpre : (Matrix.ofMeasurableEquiv (Fin d) (Fin n) ℝ : (Fin d → Fin n → ℝ) → _) ⁻¹' U =
            (matrixHomeo d n).symm ⁻¹' U := rfl
        rw [hpre]
        exact ((hU.preimage (matrixHomeo d n).symm.continuous).measure_pos volume
          (let ⟨x, hx⟩ := hne; ⟨(matrixHomeo d n) x, by simpa using hx⟩)).ne'⟩
    have _ : (ltPosGaussianMatrixMeasure (n := n) 0).IsOpenPosMeasure := hv0_m.isOpenPosMeasure
    have hP0_pos : 0 < ltPosGaussianMatrixMeasure (n := n) 0 E := hE_open.measure_pos _ hE_ne
    have hfac_lt : ENNReal.ofReal (Real.exp (-c₀) * (s ^ (d * n))⁻¹) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one, Real.exp_neg,
        inv_mul_lt_iff₀ (Real.exp_pos c₀), mul_one]; exact hs_lt
    rw [hEqE] at hle
    exact not_lt_of_ge hle (by
      simpa [mul_one, mul_comm] using
        ENNReal.mul_lt_mul_right hP0_pos.ne' (measure_ne_top _ _) hfac_lt)
  have hfinM := (klDiv_ne_top_of_integrable_abs_llr_rpow (hQP.map hm_meas) zero_lt_one hmomM).2.1
  rw [hobj]
  exact ENNReal.toReal_pos (fun h0 ↦ hne_map (klDiv_eq_zero_iff.mp h0)) hfinM

/-- **Connection to `triangularMaxInvVec` and `sampleMaxInv_likelihoodRatio`**: left multiplication
of `n` sample columns by `L ∈ LT⁺(d)` acts equivariantly on `sampleMeanVec` and `unbiasedSampleCov`,
leaves `triangularMaxInvVec` invariant, and its likelihood ratio evaluates via
`sampleMaxInv_likelihoodRatio` for all `d < n`. -/
theorem ltPos_sample_triangularMaxInv_invariance_and_lr (hdn : d < n) (δ : Fin d → ℝ)
    (L S : PosDiagLowerTriangular d) (X : Fin n → Fin d → ℝ)
    (hS : unbiasedSampleCov X = S.1 * S.1ᵀ) :
    let LX : Fin n → Fin d → ℝ := fun k ↦ L.1 *ᵥ X k
    sampleMeanVec LX = L.1 *ᵥ sampleMeanVec X ∧
    unbiasedSampleCov LX = (L * S).1 * (L * S).1ᵀ ∧
    triangularMaxInvVec n (L * S) (sampleMeanVec LX) = triangularMaxInvVec n S (sampleMeanVec X) ∧
    triangularMaxInvDensity (Real.sqrt n • δ) ((n : ℝ) - 1)
        (triangularMaxInvVec n S (sampleMeanVec X)) /
      triangularMaxInvDensity 0 ((n : ℝ) - 1) (triangularMaxInvVec n S (sampleMeanVec X)) =
      Real.exp (-((n : ℝ) / 2) * ∑ i : Fin d, δ i ^ 2) *
        ∫ t, Real.exp ((n : ℝ) * dotProduct δ (lowerTriangleMatrix d t *ᵥ
          ((choleskyOneAddOuter (triangularMaxInvVec n S (sampleMeanVec X)))⁻¹.1 *ᵥ
            triangularMaxInvVec n S (sampleMeanVec X)))) ∂scaledBartlettLaw d n := by
  intro LX
  have hmean : sampleMeanVec LX = L.1 *ᵥ sampleMeanVec X := by
    simp only [sampleMeanVec_def, Matrix.mulVec_smul, Matrix.mulVec_sum, LX]
  have hcov : unbiasedSampleCov LX = (L * S).1 * (L * S).1ᵀ := by
    have hterm : ∀ k : Fin n,
        Matrix.vecMulVec (LX k - sampleMeanVec LX) (LX k - sampleMeanVec LX) =
          L.1 * Matrix.vecMulVec (X k - sampleMeanVec X) (X k - sampleMeanVec X) * L.1ᵀ :=
      fun k ↦ by
        rw [hmean, ← Matrix.mulVec_sub]; ext i j
        simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [unbiasedSampleCov_def, Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Matrix.sum_mul,
      ← Matrix.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul, ← unbiasedSampleCov_def, hS,
      coe_mul_ltPos, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hinv : triangularMaxInvVec n (L * S) (sampleMeanVec LX) =
      triangularMaxInvVec n S (sampleMeanVec X) := by
    rw [triangularMaxInvVec_def, triangularMaxInvVec_def, hmean, mul_inv_rev, coe_mul_ltPos,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, ← coe_mul_ltPos L⁻¹ L, inv_mul_cancel, coe_one_ltPos,
      Matrix.mul_one]
  exact ⟨hmean, hcov, hinv, sampleMaxInv_likelihoodRatio δ (Nat.cast_lt.mpr hdn)
    (triangularMaxInvVec n S (sampleMeanVec X))⟩

end LowerTriangularApplication

/-! ### Part 4: Sharpness Counterexample for Bound-for-A MCT (`HaarPaper.tex` L2010–2015) -/

section BoundForAMCTCounterexample

/-- **Sharpness counterexample to the un-truncated Bound-for-A MCT step (`HaarPaper.tex`,
L2007–2015)**: on the locally compact Polish amenable group `G = Multiplicative ℝ` (Haar measure
`lam = volume`) and discrete maximal-invariant space `ℕ`, `Q^M {k} = 6 / (π² (k + 1)²)` and the
Haar-dominated Gaussian kernel `κP k = N((k+1)², 1)` satisfy `P₁ = Q₁ = Q^M ⊗ₘ κP ≪ count × lam`,
`klDiv P₁ P₁ = 0`, and all `(1 + ε)` LLR moments finite, yet for every compact `L`:
1. `∫⁻ k, (if κP k L = 0 then ⊤ else ENNReal.ofReal (-Real.log (κP k L).toReal)) ∂Q^M = ⊤`,
2. whenever `(interior L).Nonempty` (e.g. every compact neighborhood `L_i` of `1`),
   `∀ k, 0 < κP k L`, `∫⁻ k, ENNReal.ofReal (-Real.log (κP k L).toReal) ∂Q^M = ⊤`, and
   `¬ Integrable (fun k ↦ Real.log (κP k L).toReal) Q^M`. -/
theorem bound_for_A_mct_integrability_counterexample :
    let lam : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
    let w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (6 / (π ^ 2 * ((k : ℝ) + 1) ^ 2))
    let QM : Measure ℕ := Measure.count.withDensity w
    let κP : Kernel ℕ (Multiplicative ℝ) := Kernel.ofFunOfCountable fun k ↦
      (gaussianReal (((k : ℝ) + 1) ^ 2) 1).map Multiplicative.ofAdd
    let P₁ : Measure (ℕ × Multiplicative ℝ) := QM ⊗ₘ κP
    IsProbabilityMeasure QM ∧ IsMarkovKernel κP ∧
    P₁ ≪ Measure.count.prod lam ∧ klDiv P₁ P₁ = 0 ∧
    (∀ ε : ℝ, 0 < ε →
      Integrable (fun p ↦ |llr P₁ P₁ p| ^ (1 + ε)) P₁ ∧
      Integrable (fun k ↦ |llr (P₁.map Prod.fst) (P₁.map Prod.fst) k| ^ (1 + ε))
        (P₁.map Prod.fst)) ∧
    (∀ L : Set (Multiplicative ℝ), IsCompact L →
      (∫⁻ k, (if κP k L = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log (κP k L).toReal)) ∂QM)
        = ⊤) ∧
    (∀ L : Set (Multiplicative ℝ), IsCompact L → (interior L).Nonempty →
      (∀ k, 0 < κP k L) ∧
      (∫⁻ k, ENNReal.ofReal (-Real.log (κP k L).toReal) ∂QM) = ⊤ ∧
      ¬ Integrable (fun k ↦ Real.log (κP k L).toReal) QM) := by
  intro lam w QM κP P₁
  have hof : Measurable (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := fun _ h ↦ h
  have hw_tsum : ∑' k : ℕ, w k = 1 := by
    have hz' : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
      simpa [Nat.cast_add, Nat.cast_one] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    have hsum : HasSum (fun k : ℕ ↦ 6 / (π ^ 2 * ((k : ℝ) + 1) ^ 2)) 1 := by
      have hmul := hz'.mul_left (6 / π ^ 2)
      rw [show (6 / π ^ 2) * (π ^ 2 / 6) = 1 from by
        have := pow_ne_zero 2 Real.pi_ne_zero; field_simp [this]] at hmul
      exact hmul.congr_fun fun k ↦ by field_simp
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]
  have hQM_prob : IsProbabilityMeasure QM := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, hw_tsum]⟩
  have hκ_markov : IsMarkovKernel κP := ⟨fun k ↦ ⟨by
    change ((gaussianReal (((k : ℝ) + 1) ^ 2) 1).map Multiplicative.ofAdd) univ = 1
    rw [Measure.map_apply hof MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hP1_ac : P₁ ≪ Measure.count.prod lam := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [Measure.prod_apply hs, lintegral_count, tsum_eq_zero_iff] at h0
    rw [Measure.compProd_apply hs,
      lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
      lintegral_count, tsum_eq_zero_iff]
    intro k
    have hgk : κP k (Prod.mk k ⁻¹' s) = 0 := by
      change ((gaussianReal (((k : ℝ) + 1) ^ 2) 1).map Multiplicative.ofAdd) (Prod.mk k ⁻¹' s) = 0
      rw [Measure.map_apply hof (hs.preimage measurable_prodMk_left)]
      exact (gaussianReal_absolutelyContinuous _ one_ne_zero) (h0 k)
    simp [hgk]
  have hmom : ∀ ε : ℝ, 0 < ε →
      Integrable (fun p ↦ |llr P₁ P₁ p| ^ (1 + ε)) P₁ ∧
      Integrable (fun k ↦ |llr (P₁.map Prod.fst) (P₁.map Prod.fst) k| ^ (1 + ε))
        (P₁.map Prod.fst) := fun ε hε ↦ by
    have h0 : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ],
        Integrable (fun x ↦ |llr μ μ x| ^ (1 + ε)) μ := fun μ _ ↦
      (integrable_zero _ _ _).congr <| (Measure.rnDeriv_self μ).mono fun x hx ↦ by
        simp [llr_def, hx, Real.zero_rpow (by linarith : (1 + ε) ≠ 0)]
    exact ⟨h0 P₁, h0 (P₁.map Prod.fst)⟩
  have htail : ∀ L : Set (Multiplicative ℝ), IsCompact L →
      ∃ K₀ : ℕ, ∀ k ≥ K₀, κP k L ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) + 1) ^ 2 / 2)) := by
    intro L hL
    have hLr : IsCompact ((Multiplicative.toAdd : Multiplicative ℝ → ℝ) '' L) :=
      hL.image (continuous_id : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ))
    obtain ⟨B, hB⟩ := (hLr.union (isCompact_singleton (x := (0 : ℝ)))).bddAbove
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * B + 1)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    set μk : ℝ := ((k : ℝ) + 1) ^ 2; have hB0 : 0 ≤ B := hB (Or.inr rfl)
    have hμk : 2 * B + 1 ≤ μk := by
      have : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; nlinarith
    have hle1 : κP k L ≤ gaussianReal μk 1 (Iic B) := by
      change ((gaussianReal μk 1).map Multiplicative.ofAdd) L ≤ _
      rw [Measure.map_apply hof hL.isClosed.measurableSet]
      exact measure_mono fun x hx ↦ hB (Or.inl ⟨Multiplicative.ofAdd x, hx, rfl⟩)
    have hshift : gaussianReal μk 1 (Iic B) = gaussianReal 0 1 (Ici (μk - B)) := by
      have h1 : (gaussianReal 0 1).map (fun x ↦ μk - x) = gaussianReal μk 1 := by
        have hcomp : (fun x : ℝ ↦ μk - x) = (fun x ↦ x + μk) ∘ (fun x ↦ -x) :=
          funext fun x ↦ by dsimp only [Function.comp_apply]; ring
        rw [hcomp, ← Measure.map_map (measurable_add_const μk) measurable_neg,
          gaussianReal_map_neg, neg_zero, gaussianReal_map_add_const, zero_add]
      rw [← h1, Measure.map_apply (measurable_const_sub μk) measurableSet_Iic]
      congr 1; ext x; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro <;> linarith
    have hchernoff : (gaussianReal 0 1).real (Ici (μk - B)) ≤ Real.exp (-(μk - B) + 1 / 2) := by
      have hc := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id)
        (μk - B) zero_le_one (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
      rw [mgf_id_gaussianReal] at hc
      change (gaussianReal 0 1).real (Ici (μk - B)) ≤ _ at hc
      refine hc.trans_eq ?_; rw [← Real.exp_add]; congr 1; norm_num
    refine hle1.trans ?_; rw [hshift, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hchernoff.trans (Real.exp_le_exp.mpr (by linarith)))
  have htsum_top : ∀ {f : ℕ → ℝ≥0∞} {K₀ : ℕ} {c : ℝ≥0∞}, 0 < c → (∀ k ≥ K₀, c ≤ f k) →
      ∑' k, f k = ⊤ := fun {f K₀ c} hc hge ↦ by
    by_contra hne
    have hc_ne_top : c ≠ ⊤ := fun htop ↦
      hne (top_unique (htop ▸ (hge K₀ le_rfl).trans (le_tsum f K₀)))
    obtain ⟨N, hN⟩ := exists_nat_gt ((∑' k, f k).toReal / c.toReal)
    have hNle : (N : ℝ≥0∞) * c ≤ ∑' k, f k :=
      (by rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] :
        (N : ℝ≥0∞) * c = ∑ _ ∈ Finset.Ico K₀ (K₀ + N), c).trans_le <|
        (Finset.sum_le_sum fun k hk ↦ hge k (Finset.mem_Ico.mp hk).1).trans (sum_le_tsum _)
    have hNreal : (N : ℝ) * c.toReal ≤ (∑' k, f k).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.toReal_mono hne hNle
    exact not_lt_of_ge ((le_div_iff₀ (ENNReal.toReal_pos hc.ne' hc_ne_top)).mpr hNreal) hN
  have hdiv_ext : ∀ L : Set (Multiplicative ℝ), IsCompact L →
      (∫⁻ k, (if κP k L = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log (κP k L).toReal)) ∂QM)
        = ⊤ := fun L hL ↦ by
    obtain ⟨K₀, hK₀⟩ := htail L hL
    rw [lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
      lintegral_count]; simp only [Pi.mul_apply]
    refine htsum_top (K₀ := K₀) (c := ENNReal.ofReal (3 / π ^ 2))
      (ENNReal.ofReal_pos.mpr (by positivity)) fun k hk ↦ ?_
    dsimp only [w]
    by_cases h0 : κP k L = 0
    · have hpos_w : ENNReal.ofReal (6 / (π ^ 2 * ((k : ℝ) + 1) ^ 2)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      simp only [h0, ↓reduceIte, ENNReal.mul_top hpos_w]
      exact le_top
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < (κP k L).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
      have hlog : ((k : ℝ) + 1) ^ 2 / 2 ≤ -Real.log (κP k L).toReal := by
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK₀ k hk)
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hle
        linarith [Real.log_le_log hpos hle, Real.log_exp (-((k : ℝ) + 1) ^ 2 / 2)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 3 / π ^ 2 = 6 / (π ^ 2 * ((k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1) ^ 2 / 2) := by
            have h1 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            have hpi : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero; field_simp [h1, hpi]; ring
        _ ≤ 6 / (π ^ 2 * ((k : ℝ) + 1) ^ 2) * (-Real.log (κP k L).toReal) := by gcongr
  refine ⟨hQM_prob, hκ_markov, hP1_ac, klDiv_self P₁, hmom, hdiv_ext, fun L hL hne ↦ ?_⟩
  have hpos_all : ∀ k, 0 < κP k L := fun k ↦ by
    have _ : (gaussianReal (((k : ℝ) + 1) ^ 2) 1).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' _ one_ne_zero).isOpenPosMeasure
    change 0 < ((gaussianReal (((k : ℝ) + 1) ^ 2) 1).map Multiplicative.ofAdd) L
    rw [Measure.map_apply hof hL.isClosed.measurableSet]
    obtain ⟨x, hx⟩ := hne
    have hsub : (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) ⁻¹' interior L ⊆
        interior ((Multiplicative.ofAdd : ℝ → Multiplicative ℝ) ⁻¹' L) :=
      interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage
        (continuous_id : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ)))
    exact lt_of_lt_of_le (isOpen_interior.measure_pos _
      ⟨Multiplicative.toAdd x, hsub (by simpa using hx)⟩) (measure_mono interior_subset)
  have htop_plain : (∫⁻ k, ENNReal.ofReal (-Real.log (κP k L).toReal) ∂QM) = ⊤ :=
    (lintegral_congr fun k ↦ by simp [(hpos_all k).ne']).symm.trans (hdiv_ext L hL)
  refine ⟨hpos_all, htop_plain, fun hint ↦ ?_⟩
  have hfin := hint.hasFiniteIntegral
  have hnorm : (fun k ↦ ‖Real.log (κP k L).toReal‖ₑ) =
      fun k ↦ ENNReal.ofReal (-Real.log (κP k L).toReal) := funext fun k ↦ by
    have hle1 : (κP k L).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κP k) (s := L))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (Real.log_nonpos ENNReal.toReal_nonneg hle1)]
  rw [HasFiniteIntegral, hnorm, htop_plain] at hfin; exact lt_irrefl ⊤ hfin

end BoundForAMCTCounterexample

end Papers.arxiv_2208_07610

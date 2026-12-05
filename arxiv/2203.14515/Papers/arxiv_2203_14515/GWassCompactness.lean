module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2203_14515.CoupledUniqueness
public import Papers.arxiv_2203_14515.Defs

import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Sub
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Support

/-!
# Generalized Wasserstein Duality, Compactness, and Diagonal Arzelà–Ascoli

Analytical tools for `gWassDist` (`W^g`) and `stateDist` on `ℝ^m × 𝓜(ℝ^n)` for Xiaoqian Gong and
Benedetto Piccoli, *A measure model for the spread of viral infections with mutations*
(`arXiv:2203.14515`): bounded-Lipschitz duality (`abs_integral_sub_le_gWassDist`), continuity of
`μ ↦ ∫ ∇f · v dV[μ]` (`abs_integral_fderiv_V_sub_le`), weak-to-`W^g` convergence, support closure,
Prokhorov compactness & completeness (`tendsto_gWassDist_of_tendsto_finiteMeasure`,
`support_subset_closedBall_of_tendsto_gWassDist`, `exists_subseq_tendsto_gWassDist`,
`exists_limit_of_cauchy_gWassDist`), and Arzelà–Ascoli / diagonal extraction
(`exists_subseq_tendsto_uniformly_stateDist`, `exists_diag_subseq_tendsto_uniformly_stateDist`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

/-! ### 1. Shared measure/transport helpers and bounded-Lipschitz duality for `W^g` -/

private theorem measure_sub_univ_eq {X : Type*} [MeasurableSpace X] {μ μ' : Measure X}
    [IsFiniteMeasure μ] (hle : μ' ≤ μ) : (μ - μ') univ = μ univ - μ' univ := by
  have : IsFiniteMeasure μ' := isFiniteMeasure_of_le μ hle
  exact ENNReal.eq_sub_of_add_eq (measure_ne_top μ' univ) <| by
    simpa [add_apply] using congrArg (· univ) (Measure.sub_add_cancel_of_le hle)

private theorem measure_fst_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) : ρ.fst univ = ρ univ := by
  rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]

private theorem isFiniteMeasure_of_isCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    (hT : TauCeti.IsCoupling T μ ν) : IsFiniteMeasure T :=
  ⟨by rw [← measure_fst_univ T, hT.fst_eq]; exact measure_lt_top μ univ⟩

private theorem abs_integral_le_mul_measureReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ᵐ x ∂μ, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M * μ.real univ := by
  calc |∫ x, f x ∂μ| ≤ ∫ x, ‖f x‖ ∂μ := (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm f
    _ ≤ ∫ _, M ∂μ := by
        by_cases hint : Integrable (fun x ↦ ‖f x‖) μ
        · exact integral_mono_ae hint (integrable_const M)
            (hf.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
        · rw [integral_undef hint, integral_const, smul_eq_mul]
          exact mul_nonneg ENNReal.toReal_nonneg hM
    _ = M * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]

private theorem integrable_dist_and_integral_eq {Z Y : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [PseudoMetricSpace Y] {π : Measure Z}
    {d₁ d₂ : Z → Y} (hd₁ : Continuous d₁) (hd₂ : Continuous d₂)
    (hfin : ∫⁻ z, edist (d₁ z) (d₂ z) ∂π ≠ ∞) :
    Integrable (fun z ↦ dist (d₁ z) (d₂ z)) π ∧
      ∫ z, dist (d₁ z) (d₂ z) ∂π = (∫⁻ z, edist (d₁ z) (d₂ z) ∂π).toReal := by
  have hmeas : AEStronglyMeasurable (fun z ↦ dist (d₁ z) (d₂ z)) π :=
    (continuous_dist.comp (hd₁.prodMk hd₂)).aestronglyMeasurable
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral]
    have hEq : (∫⁻ z, ‖dist (d₁ z) (d₂ z)‖ₑ ∂π) = ∫⁻ z, edist (d₁ z) (d₂ z) ∂π :=
      lintegral_congr fun z ↦ by rw [Real.eNorm_eq_ofReal dist_nonneg, edist_dist]
    exact hEq.symm ▸ hfin.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ dist_nonneg) hmeas]
    exact congrArg ENNReal.toReal <| lintegral_congr fun z ↦ (edist_dist (d₁ z) (d₂ z)).symm

private theorem abs_integral_sub_le_split {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {ρ₁ ρ₂ ρ₁' ρ₂' : Measure X} {T : Measure (X × X)} [IsFiniteMeasure ρ₁]
    [IsFiniteMeasure ρ₂] (h1 : ρ₁' ≤ ρ₁) (h2 : ρ₂' ≤ ρ₂) (hT : TauCeti.IsCoupling T ρ₁' ρ₂')
    {g : X → ℝ} (hg : Continuous g) (hi1 : Integrable g ρ₁') (hi2 : Integrable g ρ₂')
    (his1 : Integrable g (ρ₁ - ρ₁')) (his2 : Integrable g (ρ₂ - ρ₂'))
    (hTi1 : Integrable (fun q : X × X ↦ g q.1) T) (hTi2 : Integrable (fun q : X × X ↦ g q.2) T) :
    |∫ x, g x ∂ρ₁ - ∫ x, g x ∂ρ₂| ≤
      |∫ x, g x ∂(ρ₁ - ρ₁')| + |∫ x, g x ∂(ρ₂ - ρ₂')| + |∫ q, (g q.1 - g q.2) ∂T| := by
  have := isFiniteMeasure_of_le ρ₁ h1; have := isFiniteMeasure_of_le ρ₂ h2
  have hA1 : ∫ x, g x ∂ρ₁ = ∫ x, g x ∂(ρ₁ - ρ₁') + ∫ x, g x ∂ρ₁' := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le h1]
    exact integral_add_measure his1 hi1
  have hA2 : ∫ x, g x ∂ρ₂ = ∫ x, g x ∂(ρ₂ - ρ₂') + ∫ x, g x ∂ρ₂' := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le h2]
    exact integral_add_measure his2 hi2
  have hB1 : ∫ x, g x ∂ρ₁' = ∫ q, g q.1 ∂T := by
    rw [← hT.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  have hB2 : ∫ x, g x ∂ρ₂' = ∫ q, g q.2 ∂T := by
    rw [← hT.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  rw [show ∫ x, g x ∂ρ₁ - ∫ x, g x ∂ρ₂ =
      ∫ x, g x ∂(ρ₁ - ρ₁') - ∫ x, g x ∂(ρ₂ - ρ₂') + ∫ q, (g q.1 - g q.2) ∂T by
    rw [hA1, hA2, hB1, hB2, integral_sub hTi1 hTi2]; ring]
  linarith [abs_add_le (∫ x, g x ∂(ρ₁ - ρ₁') - ∫ x, g x ∂(ρ₂ - ρ₂')) (∫ q, (g q.1 - g q.2) ∂T),
    abs_sub (∫ x, g x ∂(ρ₁ - ρ₁')) (∫ x, g x ∂(ρ₂ - ρ₂'))]

private theorem gWassMinimizer_sum_toReal {X : Type*} [MeasurableSpace X] [EDist X]
    {μ ν μ' ν' : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmin : IsGWassMinimizer μ ν μ' ν') :
    TauCeti.wassersteinEDist 1 μ' ν' ≠ ∞ ∧
      (μ univ - μ' univ).toReal + (ν univ - ν' univ).toReal +
        (TauCeti.wassersteinEDist 1 μ' ν').toReal = gWassDist μ ν := by
  obtain ⟨_, _, _, heq⟩ := isGWassMinimizer_iff.mp hmin
  have hW1_ne : TauCeti.wassersteinEDist 1 μ' ν' ≠ ∞ := fun htop ↦
    genWassersteinEDist_ne_top ENNReal.one_ne_top 1 1 μ ν
      (by rw [htop, add_top] at heq; exact heq.symm)
  have h1 : μ univ - μ' univ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ univ) tsub_le_self
  have h2 : ν univ - ν' univ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top ν univ) tsub_le_self
  refine ⟨hW1_ne, ?_⟩
  rw [gWassDist_def, genWassersteinDist_def]; simp only [ENNReal.coe_one]
  rw [← heq, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hW1_ne, ENNReal.toReal_add h1 h2]

/-- Bounded-Lipschitz (Kantorovich–Rubinstein) duality for `W^g`: for any bounded `L`-Lipschitz
function `f` with `|f| ≤ M` on a Polish metric space,
`|∫ f dμ - ∫ f dν| ≤ max L M * W^g(μ, ν)`. -/
theorem abs_integral_sub_le_gWassDist {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hbound : ∀ x, |f x| ≤ M) (hlip : ∀ x y, |f x - f y| ≤ L * dist x y) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ max L M * gWassDist μ ν := by
  have hf_cont : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [Real.dist_eq]; exact hlip x y).continuous
  have hf_int : ∀ (ρ : Measure X) [IsFiniteMeasure ρ], Integrable f ρ := fun ρ _ ↦
    Integrable.of_bound hf_cont.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbound x)
  obtain ⟨μ', ν', hmin⟩ := exists_isGWassMinimizer μ ν
  obtain ⟨hμ', hν', _, _⟩ := isGWassMinimizer_iff.mp hmin
  obtain ⟨hW1_ne, hsum⟩ := gWassMinimizer_sum_toReal hmin
  have := isFiniteMeasure_of_le μ hμ'; have := isFiniteMeasure_of_le ν hν'
  have := isFiniteMeasure_of_le μ (Measure.sub_le (ν := μ'))
  have := isFiniteMeasure_of_le ν (Measure.sub_le (ν := ν'))
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top μ' ν'
    (TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top hW1_ne)
  have := isFiniteMeasure_of_isCoupling hπ
  have hlint : ∫⁻ z : X × X, edist z.1 z.2 ∂π = TauCeti.wassersteinEDist 1 μ' ν' := by
    have hopt := (TauCeti.isOptimalCoupling_edist_rpow_iff continuous_edist.measurable
      one_ne_zero ENNReal.one_ne_top).mpr ⟨hπ, hπ_opt⟩
    simpa [TauCeti.wassersteinEDist_one_eq_transportCost continuous_edist.measurable] using
      hopt.lintegral_eq
  obtain ⟨hdist_int, hdist_eq⟩ := integrable_dist_and_integral_eq continuous_fst continuous_snd
    (hlint.symm ▸ hW1_ne)
  have hf_comp : ∀ {p : X × X → X}, Continuous p → Integrable (fun z ↦ f (p z)) π := fun {p} hp ↦
    Integrable.of_bound (hf_cont.comp hp).aestronglyMeasurable M
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hbound (p z))
  have htri := abs_integral_sub_le_split hμ' hν' hπ hf_cont (hf_int μ') (hf_int ν')
    (hf_int (μ - μ')) (hf_int (ν - ν')) (hf_comp continuous_fst) (hf_comp continuous_snd)
  have hA : |∫ x, f x ∂(μ - μ')| ≤ M * (μ univ - μ' univ).toReal := by
    simpa [Measure.real, measure_sub_univ_eq hμ'] using
      abs_integral_le_mul_measureReal (μ - μ') hM (Eventually.of_forall hbound)
  have hB : |∫ x, f x ∂(ν - ν')| ≤ M * (ν univ - ν' univ).toReal := by
    simpa [Measure.real, measure_sub_univ_eq hν'] using
      abs_integral_le_mul_measureReal (ν - ν') hM (Eventually.of_forall hbound)
  have hC : |∫ z : X × X, (f z.1 - f z.2) ∂π| ≤ L * (TauCeti.wassersteinEDist 1 μ' ν').toReal := by
    rw [← hlint, ← hdist_eq, ← integral_const_mul]
    exact ((Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _).trans <|
      integral_mono_ae ((hf_comp continuous_fst).sub (hf_comp continuous_snd)).norm
        (hdist_int.const_mul L)
        (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hlip z.1 z.2)
  have hmax : M * (μ univ - μ' univ).toReal + M * (ν univ - ν' univ).toReal +
      L * (TauCeti.wassersteinEDist 1 μ' ν').toReal ≤ max L M * gWassDist μ ν := by
    calc _ ≤ max L M * (μ univ - μ' univ).toReal + max L M * (ν univ - ν' univ).toReal +
            max L M * (TauCeti.wassersteinEDist 1 μ' ν').toReal := by
          gcongr; exacts [le_max_right L M, le_max_right L M, le_max_left L M]
      _ = max L M * gWassDist μ ν := by rw [← hsum]; ring
  linarith

/-! ### 2. Continuity of `μ ↦ ∫ ∇f(y) · v dV[μ]` -/

private theorem ae_mem_support_of_secondCountable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X]
    (μ : Measure X) : ∀ᵐ x ∂μ, x ∈ μ.support :=
  ae_iff.mpr (Measure.measure_compl_support (μ := μ))

/-- Under `(H:bound)` and `(OM:Lip-V)`, for every `f ∈ C_c^∞(ℝ^n)` the functional
`μ ↦ ∫ ∇f(y) · v dV[μ]` is Lipschitz with respect to `W^g` on measures supported in
`closedBall 0 R`. -/
theorem abs_integral_fderiv_V_sub_le {n : ℕ}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    (hPVF : IsPVF V) (hsub : IsSupportSublinear V)
    {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    {f : Euc n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f) :
    ∃ Cf > (0 : ℝ), ∀ μ ν : Measure (Euc n),
      IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν →
      μ.support ⊆ Metric.closedBall 0 R → ν.support ⊆ Metric.closedBall 0 R →
      velocityGWassOp (V μ) (V ν) ≤ ENNReal.ofReal (K * gWassDist μ ν) →
      |∫ p, fderiv ℝ f p.1 p.2 ∂(V μ) - ∫ p, fderiv ℝ f p.1 p.2 ∂(V ν)| ≤ Cf * gWassDist μ ν := by
  obtain ⟨C, hCpos, hC⟩ := isSupportSublinear_iff.mp hsub
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hdf_cont : Continuous (fderiv ℝ f) :=
    (hf.of_le (m := 1) (by simp)).continuous_fderiv one_ne_zero
  obtain ⟨M₁, hM₁⟩ := hdf_cont.bounded_above_of_compact_support (hsupp.fderiv ℝ)
  obtain ⟨M₂, hM₂⟩ := ((hf2.fderiv_right (by norm_num)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support ((hsupp.fderiv ℝ).fderiv ℝ)
  set B₁ : ℝ := max M₁ 0; set B₂ : ℝ := max M₂ 0; set Mv : ℝ := C * (1 + R)
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _
  have hB₂_nn : 0 ≤ B₂ := le_max_right _ _
  have hB₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁ := fun x ↦ (hM₁ x).trans (le_max_left _ _)
  have hdf_lip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B₂ * dist x y := fun x y ↦ by
    simpa [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ ↦ (hf2.fderiv_right (by norm_num)).differentiable one_ne_zero z)
      (fun z _ ↦ (hM₂ z).trans (le_max_left _ _)) convex_univ (mem_univ y) (mem_univ x)
  set Cf : ℝ := max (B₁ * Mv) (B₂ * Mv) + B₁ * K + 1
  refine ⟨Cf, by positivity, fun μ ν hμ hν hμR hνR hvel_le ↦ ?_⟩
  obtain ⟨hVμ, hVμ_fst⟩ := isPVF_iff.mp hPVF μ hμ; obtain ⟨hVν, hVν_fst⟩ := isPVF_iff.mp hPVF ν hν
  have := hμ.isFiniteMeasure; have := hν.isFiniteMeasure
  have := hVμ.isFiniteMeasure; have := hVν.isFiniteMeasure
  have hcont_eval : Continuous (fun p : TangentEuc n ↦ fderiv ℝ f p.1 p.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc n) (F := ℝ)).continuous.comp
      ((hdf_cont.comp continuous_fst).prodMk continuous_snd)
  have hvel_ae_μ : ∀ᵐ p ∂(V μ), ‖p.2‖ ≤ Mv :=
    (ae_mem_support_of_secondCountable (V μ)).mono fun p hp ↦ hC μ hμ R hR hμR p hp
  have hvel_ae_ν : ∀ᵐ p ∂(V ν), ‖p.2‖ ≤ Mv :=
    (ae_mem_support_of_secondCountable (V ν)).mono fun p hp ↦ hC ν hν R hR hνR p hp
  have hnorm_le : ∀ p : TangentEuc n, ‖p.2‖ ≤ Mv → ‖fderiv ℝ f p.1 p.2‖ ≤ B₁ * Mv := fun p hp ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hB₁ p.1) hp (norm_nonneg _) hB₁_nn)
  have hint_of_le : ∀ {ρ σ : Measure (TangentEuc n)} [IsFiniteMeasure σ],
      ρ ≤ σ → (∀ᵐ p ∂σ, ‖p.2‖ ≤ Mv) →
      Integrable (fun p : TangentEuc n ↦ fderiv ℝ f p.1 p.2) ρ := fun {ρ σ} _ hle hσ ↦ by
    have := isFiniteMeasure_of_le σ hle
    exact Integrable.of_bound hcont_eval.aestronglyMeasurable (B₁ * Mv)
      (Filter.Eventually.mono ((Measure.absolutelyContinuous_of_le hle).ae_le hσ) hnorm_le)
  have hSub : ∀ {ρ ρ' : Measure (TangentEuc n)} {σ : Measure (Euc n)} [IsFiniteMeasure ρ],
      ρ' ≤ ρ → ρ.fst = σ → (∀ᵐ p ∂ρ, ‖p.2‖ ≤ Mv) →
      |∫ p, fderiv ℝ f p.1 p.2 ∂(ρ - ρ')| ≤ (B₁ * Mv) * (σ univ - ρ'.fst univ).toReal := by
    intro ρ ρ' σ _ hle hfst hae
    have := isFiniteMeasure_of_le ρ (Measure.sub_le (ν := ρ'))
    have hmass : (ρ - ρ') univ = σ univ - ρ'.fst univ := by
      rw [measure_sub_univ_eq hle, ← measure_fst_univ ρ, ← measure_fst_univ ρ', hfst]
    simpa [Measure.real, hmass] using abs_integral_le_mul_measureReal (ρ - ρ') (by positivity)
      (Filter.Eventually.mono ((Measure.absolutelyContinuous_of_le Measure.sub_le).ae_le hae)
        fun p hp ↦ by simpa [Real.norm_eq_abs] using hnorm_le p hp)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : velocityGWassOp (V μ) (V ν) <
      ENNReal.ofReal (K * gWassDist μ ν) + ENNReal.ofReal (ε / (B₁ + 1)) :=
    lt_of_le_of_lt hvel_le (ENNReal.lt_add_right ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))).ne')
  rw [velocityGWassOp_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨V₁', V₂', T, h1, h2, hT, hmin, hopt, hT_vel⟩ := hlt
  have := isFiniteMeasure_of_le (V μ) h1; have := isFiniteMeasure_of_le (V ν) h2
  have := isFiniteMeasure_of_isCoupling hT
  have hT_int : ∀ {p : TangentEuc n × TangentEuc n → TangentEuc n} {ρ ρ' : Measure (TangentEuc n)},
      Continuous p → T.map p = ρ' → ρ' ≤ ρ → (∀ᵐ x ∂ρ, ‖x.2‖ ≤ Mv) →
      (∀ᵐ q ∂T, ‖(p q).2‖ ≤ Mv) ∧ Integrable (fun q ↦ fderiv ℝ f (p q).1 (p q).2) T := by
    intro p ρ ρ' hp hmap hle hae
    have hq : ∀ᵐ q ∂T, ‖(p q).2‖ ≤ Mv := ae_of_ae_map hp.measurable.aemeasurable
      (hmap ▸ (Measure.absolutelyContinuous_of_le hle).ae_le hae)
    exact ⟨hq, Integrable.of_bound (hcont_eval.comp hp).aestronglyMeasurable (B₁ * Mv)
      (hq.mono fun q h ↦ hnorm_le (p q) h)⟩
  obtain ⟨hT_ae1, hT_int1⟩ := hT_int continuous_fst hT.fst_eq h1 hvel_ae_μ
  obtain ⟨_, hT_int2⟩ := hT_int continuous_snd hT.snd_eq h2 hvel_ae_ν
  rw [hVμ_fst, hVν_fst] at hmin; obtain ⟨hW1_ne, hsum_real⟩ := gWassMinimizer_sum_toReal hmin
  have hbase_lint : ∫⁻ q, edist q.1.1 q.2.1 ∂T = TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst := by
    rw [TauCeti.wassersteinEDist_one_eq_transportCost continuous_edist.measurable,
      ← hopt.lintegral_eq, lintegral_map continuous_edist.measurable measurable_projBasePair]
    exact lintegral_congr fun q ↦ by simp [projBasePair_apply]
  obtain ⟨hbase_int, hbase_eq⟩ := integrable_dist_and_integral_eq
    (d₁ := fun q : TangentEuc n × TangentEuc n ↦ q.1.1) (d₂ := fun q ↦ q.2.1)
    (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
    (hbase_lint.symm ▸ hW1_ne)
  obtain ⟨hvel_int, hvel_eq⟩ := integrable_dist_and_integral_eq
    (d₁ := fun q : TangentEuc n × TangentEuc n ↦ q.1.2) (d₂ := fun q ↦ q.2.2)
    (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)
    (ne_top_of_lt (hT_vel.trans_le le_top))
  have hvel_real : ∫ q, dist q.1.2 q.2.2 ∂T ≤ K * gWassDist μ ν + ε / (B₁ + 1) := by
    rw [hvel_eq]; have hnn := mul_nonneg hK (gWassDist_nonneg μ ν)
    have hT_le : ∫⁻ q, edist q.1.2 q.2.2 ∂T ≤
        ENNReal.ofReal (K * gWassDist μ ν + ε / (B₁ + 1)) := by
      rw [ENNReal.ofReal_add hnn (by positivity)]; exact hT_vel.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT_le).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hnn (by positivity)))
  have hCoupled : |∫ q, (fderiv ℝ f q.1.1 q.1.2 - fderiv ℝ f q.2.1 q.2.2) ∂T| ≤
      (B₂ * Mv) * (TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst).toReal +
      B₁ * (K * gWassDist μ ν + ε / (B₁ + 1)) := by
    have hpt : ∀ᵐ q ∂T, ‖fderiv ℝ f q.1.1 q.1.2 - fderiv ℝ f q.2.1 q.2.2‖ ≤
        (B₂ * Mv) * dist q.1.1 q.2.1 + B₁ * dist q.1.2 q.2.2 := hT_ae1.mono fun q hq ↦ by
      rw [show fderiv ℝ f q.1.1 q.1.2 - fderiv ℝ f q.2.1 q.2.2 =
          (fderiv ℝ f q.1.1 - fderiv ℝ f q.2.1) q.1.2 + fderiv ℝ f q.2.1 (q.1.2 - q.2.2) by
        simp [map_sub]]
      have htri := (norm_add_le _ _).trans (add_le_add
        (ContinuousLinearMap.le_opNorm (fderiv ℝ f q.1.1 - fderiv ℝ f q.2.1) q.1.2)
        (ContinuousLinearMap.le_opNorm (fderiv ℝ f q.2.1) (q.1.2 - q.2.2)))
      rw [← dist_eq_norm q.1.2 q.2.2] at htri
      have ha := mul_le_mul (hdf_lip q.1.1 q.2.1) hq (norm_nonneg _)
        (mul_nonneg hB₂_nn dist_nonneg)
      have hb := mul_le_mul_of_nonneg_right (hB₁ q.2.1) (dist_nonneg (x := q.1.2) (y := q.2.2))
      linarith [show (B₂ * dist q.1.1 q.2.1) * Mv = (B₂ * Mv) * dist q.1.1 q.2.1 by ring]
    calc |∫ q, (fderiv ℝ f q.1.1 q.1.2 - fderiv ℝ f q.2.1 q.2.2) ∂T|
        ≤ ∫ q, ((B₂ * Mv) * dist q.1.1 q.2.1 + B₁ * dist q.1.2 q.2.2) ∂T :=
          ((Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _).trans <|
            integral_mono_ae (hT_int1.sub hT_int2).norm
              ((hbase_int.const_mul _).add (hvel_int.const_mul _)) hpt
      _ = (B₂ * Mv) * ∫ q, dist q.1.1 q.2.1 ∂T + B₁ * ∫ q, dist q.1.2 q.2.2 ∂T := by
          rw [integral_add (hbase_int.const_mul _) (hvel_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by
          rw [hbase_eq, hbase_lint]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hvel_real hB₁_nn) _
  have htri := abs_integral_sub_le_split h1 h2 hT hcont_eval (hint_of_le h1 hvel_ae_μ)
    (hint_of_le h2 hvel_ae_ν) (hint_of_le Measure.sub_le hvel_ae_μ)
    (hint_of_le Measure.sub_le hvel_ae_ν) hT_int1 hT_int2
  have hB₁_eps : B₁ * (ε / (B₁ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set M_ab := max (B₁ * Mv) (B₂ * Mv)
  have h1le : (B₁ * Mv) * (μ univ - V₁'.fst univ).toReal +
      (B₁ * Mv) * (ν univ - V₂'.fst univ).toReal +
      (B₂ * Mv) * (TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst).toReal ≤ M_ab * gWassDist μ ν := by
    calc _ ≤ M_ab * (μ univ - V₁'.fst univ).toReal + M_ab * (ν univ - V₂'.fst univ).toReal +
            M_ab * (TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst).toReal := by
          gcongr; exacts [le_max_left _ _, le_max_left _ _, le_max_right _ _]
      _ = M_ab * gWassDist μ ν := by rw [← hsum_real]; ring
  linarith [hSub h1 hVμ_fst hvel_ae_μ, hSub h2 hVν_fst hvel_ae_ν,
    mul_le_mul_of_nonneg_right (show M_ab + B₁ * K ≤ Cf by dsimp [Cf, M_ab]; linarith)
      (gWassDist_nonneg μ ν)]

/-! ### 3. Prokhorov compactness, support closure, and completeness in `W^g` -/

private theorem isFiniteMeasure_coe_nnreal_smul {X : Type*} [MeasurableSpace X] (c : ℝ≥0)
    (p : Measure X) [IsFiniteMeasure p] : IsFiniteMeasure ((c : ℝ≥0∞) • p) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top p univ)⟩

private theorem gWassDist_smul_same_le {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (a b : ℝ≥0) (p : Measure X) [IsFiniteMeasure p] :
    gWassDist ((a : ℝ≥0∞) • p) ((b : ℝ≥0∞) • p) ≤ |(a : ℝ) - (b : ℝ)| * p.real univ := by
  have hle : ∀ c d : ℝ≥0, c ≤ d →
      gWassDist ((c : ℝ≥0∞) • p) ((d : ℝ≥0∞) • p) ≤ ((d : ℝ) - (c : ℝ)) * p.real univ := by
    intro c d hcd
    have hsum : (d : ℝ≥0∞) • p = (c : ℝ≥0∞) • p + ((d - c : ℝ≥0) : ℝ≥0∞) • p := by
      rw [← add_smul]; congr 1; exact_mod_cast (add_tsub_cancel_of_le hcd).symm
    have := isFiniteMeasure_coe_nnreal_smul c p; have := isFiniteMeasure_coe_nnreal_smul (d - c) p
    have hadd := gWassDist_add_le ((c : ℝ≥0∞) • p) 0 ((c : ℝ≥0∞) • p) (((d - c : ℝ≥0) : ℝ≥0∞) • p)
    rw [add_zero, ← hsum, gWassDist_self, zero_add, gWassDist_zero_left] at hadd
    exact hadd.trans_eq (by
      rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
        NNReal.coe_sub hcd, Measure.real])
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]; exact hle a b hab
  · rw [gWassDist_comm continuous_edist.measurable,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hba))]; exact hle b a hba

/-- Weak convergence of finite measures on a Polish space implies `W^g` convergence. -/
theorem tendsto_gWassDist_of_tendsto_finiteMeasure {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (htend : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun k ↦ gWassDist (μs k : Measure X) (μ : Measure X)) atTop (𝓝 0) := by
  have hmass : Tendsto (fun k ↦ ((μs k).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp htend.mass
  by_cases hzero : μ = 0
  · have hμ0 : (μ : Measure X) = 0 := congrArg (fun m : FiniteMeasure X ↦ (m : Measure X)) hzero
    have hEq : (fun k ↦ gWassDist (μs k : Measure X) (μ : Measure X)) =
        fun k ↦ ((μs k).mass : ℝ) := funext fun k ↦ by
      rw [hμ0, gWassDist_comm continuous_edist.measurable, gWassDist_zero_left,
        FiniteMeasure.measureReal_eq_coe_coeFn]; rfl
    rw [hEq]; simpa [hzero] using hmass
  · have : Nonempty X := by
      by_contra hne; have : IsEmpty X := not_nonempty_iff.mp hne
      exact hzero (Subtype.ext (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s]))
    have hprob_gW : Tendsto (fun k ↦ gWassDist ((μs k).normalize : Measure X)
        (μ.normalize : Measure X)) atTop (𝓝 0) := by
      have hunb := (tendsto_probabilityMeasure_iff_tendsto_unbalancedTransportCost_edist
        zero_lt_one ENNReal.one_ne_top).mp (FiniteMeasure.tendsto_normalize_of_tendsto htend hzero)
      have hEq : (fun k ↦ genWassersteinEDist 1 1 1 ((μs k).normalize : Measure X)
          (μ.normalize : Measure X)) = fun k ↦ unbalancedTransportCost
          (fun z : X × X ↦ edist z.1 z.2) 1 ((μs k).normalize : Measure X)
          (μ.normalize : Measure X) :=
        funext fun k ↦ genWassersteinEDist_one_eq_unbalancedTransportCost
          continuous_edist.measurable 1 _ _
      simpa [gWassDist_def, genWassersteinDist_def, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hEq.symm ▸ hunb)
    have hmass_ne : ∀ νf : FiniteMeasure X, νf ≠ 0 → νf.mass ≠ 0 := fun νf hν h0 ↦
      hν (Subtype.ext (Measure.measure_univ_eq_zero.mp
        (show (νf : Measure X) univ = 0 by rw [← FiniteMeasure.ennreal_mass, h0]; rfl)))
    have hsmul_eq : ∀ νf : FiniteMeasure X, νf ≠ 0 →
        ((νf.mass : ℝ≥0∞) • (νf.normalize : Measure X)) = (νf : Measure X) := fun νf hν ↦ by
      have h2 : νf.mass • νf.normalize.toFiniteMeasure = νf := by
        rw [νf.normalize_eq_inv_mass_smul_of_ne_zero hν, smul_smul,
          mul_inv_cancel₀ (hmass_ne νf hν), one_smul]
      ext s _; simpa [smul_apply, ENNReal.smul_def] using
        congrArg (fun m : FiniteMeasure X ↦ (m : Measure X) s) h2
    have hupper : Tendsto (fun k ↦ ((μs k).mass : ℝ) * gWassDist ((μs k).normalize : Measure X)
        (μ.normalize : Measure X) + |((μs k).mass : ℝ) - (μ.mass : ℝ)|) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hmass.mul hprob_gW).add
        ((continuous_abs.tendsto ((μ.mass : ℝ) - (μ.mass : ℝ))).comp
          (hmass.sub tendsto_const_nhds))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ gWassDist_nonneg _ _) ?_ hupper
    filter_upwards [hmass.eventually (Ioi_mem_nhds
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hmass_ne μ hzero))))] with k hk
    have hkne : μs k ≠ 0 := fun h0 ↦ by simp [h0] at hk
    have := isFiniteMeasure_coe_nnreal_smul (μs k).mass ((μs k).normalize : Measure X)
    have := isFiniteMeasure_coe_nnreal_smul (μs k).mass (μ.normalize : Measure X)
    have h2 := gWassDist_smul_same_le (μs k).mass μ.mass (μ.normalize : Measure X)
    have hp1 : ((μ.normalize : Measure X)).real univ = 1 := by simp [Measure.real]
    rw [hp1, mul_one, hsmul_eq μ hzero] at h2
    have htri := gWassDist_triangle continuous_edist.measurable
      (((μs k).mass : ℝ≥0∞) • ((μs k).normalize : Measure X))
      (((μs k).mass : ℝ≥0∞) • (μ.normalize : Measure X)) (μ : Measure X)
    rw [gWassDist_smul, hsmul_eq (μs k) hkne] at htri; linarith

/-- Closedness of `supp(μ) ⊆ closedBall 0 R` under `W^g` convergence. -/
theorem support_subset_closedBall_of_tendsto_gWassDist {n : ℕ} {R : ℝ}
    {μs : ℕ → Measure (Euc n)} {μ : Measure (Euc n)}
    [∀ k, IsFiniteMeasure (μs k)] [IsFiniteMeasure μ]
    (hsupp : ∀ k, (μs k).support ⊆ Metric.closedBall 0 R)
    (htend : Tendsto (fun k ↦ gWassDist (μs k) μ) atTop (𝓝 0)) :
    μ.support ⊆ Metric.closedBall 0 R ∧ IsCompactFiniteMeasure μ := by
  have hsub : μ.support ⊆ Metric.closedBall 0 R := by
    intro x hx; by_contra hxnot
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp
      Metric.isClosed_closedBall.isOpen_compl x hxnot
    let f : Euc n → ℝ := fun y ↦ max (1 - dist y x / r) 0
    have hf_bound : ∀ y, |f y| ≤ 1 := fun y ↦
      (abs_of_nonneg (le_max_right (1 - dist y x / r) (0 : ℝ))).symm ▸
        max_le (sub_le_self 1 (div_nonneg dist_nonneg hrpos.le)) zero_le_one
    have hf_lip : ∀ y z, |f y - f z| ≤ (1 / r) * dist y z := fun y z ↦ by
      calc |f y - f z| ≤ |(1 - dist y x / r) - (1 - dist z x / r)| :=
              abs_max_sub_max_le_abs _ _ _
        _ = |dist y x - dist z x| / r := by
              rw [show (1 - dist y x / r) - (1 - dist z x / r) = (dist z x - dist y x) / r by ring,
                abs_div, abs_of_pos hrpos, abs_sub_comm]
        _ ≤ (1 / r) * dist y z := by
              rw [one_div, inv_mul_eq_div]
              exact div_le_div_of_nonneg_right (abs_dist_sub_le y z x) hrpos.le
    have hint_μs : ∀ k, ∫ y, f y ∂(μs k) = 0 := fun k ↦ integral_eq_zero_of_ae <|
      (ae_mem_support_of_secondCountable (μs k)).mono fun y hy ↦ max_eq_right <| by
        rw [sub_nonpos, one_le_div hrpos]
        by_contra hlt; push Not at hlt; exact hrsub (Metric.mem_ball.mpr hlt) (hsupp k hy)
    have hint_μ_zero : ∫ y, f y ∂μ = 0 := abs_nonpos_iff.mp <| ge_of_tendsto
      (by simpa using (tendsto_const_nhds (x := max (1 / r) 1)).mul htend)
      (Eventually.of_forall fun k ↦ by
        simpa [hint_μs k] using abs_integral_sub_le_gWassDist (μs k) μ
          (div_nonneg zero_le_one hrpos.le) zero_le_one hf_bound hf_lip)
    have hf_int : Integrable f μ := Integrable.of_bound
      ((LipschitzWith.of_dist_le_mul (K := ⟨1 / r, by positivity⟩) fun y z ↦ by
        rw [Real.dist_eq]; exact hf_lip y z).continuous.aestronglyMeasurable)
      1 (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hf_bound y)
    have hball_le : (1 / 2 : ℝ) * μ.real (Metric.ball x (r / 2)) ≤ ∫ y, f y ∂μ := by
      calc (1 / 2 : ℝ) * μ.real (Metric.ball x (r / 2))
          = ∫ _, (1 / 2 : ℝ) ∂(μ.restrict (Metric.ball x (r / 2))) := by
            rw [integral_const, smul_eq_mul, mul_comm]; simp [Measure.real]
        _ ≤ ∫ y, f y ∂(μ.restrict (Metric.ball x (r / 2))) :=
            integral_mono_ae (integrable_const _) hf_int.restrict <|
              (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun y hy ↦
                le_max_of_le_left <| by
                  have : dist y x / r ≤ 1 / 2 :=
                    (div_le_div_iff₀ hrpos two_pos).mpr (by linarith [Metric.mem_ball.mp hy])
                  linarith)
        _ ≤ ∫ y, f y ∂μ := setIntegral_le_integral hf_int
            (Eventually.of_forall fun _ ↦ le_max_right _ _)
    exact ((Measure.mem_support_iff_forall x).mp hx (Metric.ball x (r / 2))
      (Metric.ball_mem_nhds x (half_pos hrpos))).ne' <|
      ((ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm (by rw [Measure.real] at hball_le; linarith)
          ENNReal.toReal_nonneg)).resolve_right (measure_ne_top μ _)
  exact ⟨hsub, isCompactFiniteMeasure_iff.mpr ⟨inferInstance,
    (isCompact_closedBall (0 : Euc n) R).of_isClosed_subset Measure.isClosed_support hsub⟩⟩

/-- Prokhorov sequential compactness in `W^g` for measures uniformly supported in `closedBall 0 R`
with uniformly bounded total mass. -/
theorem exists_subseq_tendsto_gWassDist {n : ℕ} {R M : ℝ} (hM : 0 ≤ M)
    {μs : ℕ → Measure (Euc n)}
    (hμs : ∀ k, IsCompactFiniteMeasure (μs k) ∧ (μs k).support ⊆ Metric.closedBall 0 R ∧
      (μs k).real univ ≤ M) :
    ∃ (μ : Measure (Euc n)) (φ : ℕ → ℕ),
      IsCompactFiniteMeasure μ ∧ μ.support ⊆ Metric.closedBall 0 R ∧ μ.real univ ≤ M ∧
      StrictMono φ ∧ Tendsto (fun k ↦ gWassDist (μs (φ k)) μ) atTop (𝓝 0) := by
  have : ∀ k, IsFiniteMeasure (μs k) := fun k ↦ (hμs k).1.isFiniteMeasure
  let C : ℝ≥0 := ⟨M, hM⟩
  have hmass : ∀ k, (μs k) univ ≤ (C : ℝ≥0∞) := fun k ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μs k) univ), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hμs k).2.2
  have hTight : IsTightMeasureSet (Set.range μs) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦
      ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, by
        rintro _ ⟨k, rfl⟩
        simp [measure_mono_null (compl_subset_compl.mpr (hμs k).2.1)
          (Measure.measure_compl_support (μ := μs k))]⟩
  obtain ⟨μ, φ, hμ_fin, hφ, hμ_mass, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit μs C hmass hTight
  let σf : ℕ → FiniteMeasure (Euc n) := fun k ↦ ⟨μs (φ k), inferInstance⟩
  let μf : FiniteMeasure (Euc n) := ⟨μ, hμ_fin⟩
  have hWg : Tendsto (fun k ↦ gWassDist (μs (φ k)) μ) atTop (𝓝 0) :=
    tendsto_gWassDist_of_tendsto_finiteMeasure (μs := σf) (μ := μf)
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak)
  obtain ⟨hμ_supp, hμ_cf⟩ := support_subset_closedBall_of_tendsto_gWassDist
    (fun k ↦ (hμs (φ k)).2.1) hWg
  exact ⟨μ, φ, hμ_cf, hμ_supp,
    (ENNReal.toReal_mono ENNReal.coe_ne_top hμ_mass).trans_eq (by rw [ENNReal.coe_toReal]; rfl),
    hφ, hWg⟩

/-- Cauchy completeness in `W^g` on bounded balls with uniformly bounded total mass. -/
theorem exists_limit_of_cauchy_gWassDist {n : ℕ} {R M : ℝ} (hM : 0 ≤ M)
    {μs : ℕ → Measure (Euc n)}
    (hμs : ∀ k, IsCompactFiniteMeasure (μs k) ∧ (μs k).support ⊆ Metric.closedBall 0 R ∧
      (μs k).real univ ≤ M)
    (hcauchy : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, gWassDist (μs i) (μs j) < ε) :
    ∃ μ : Measure (Euc n),
      IsCompactFiniteMeasure μ ∧ μ.support ⊆ Metric.closedBall 0 R ∧ μ.real univ ≤ M ∧
      Tendsto (fun k ↦ gWassDist (μs k) μ) atTop (𝓝 0) := by
  have : ∀ k, IsFiniteMeasure (μs k) := fun k ↦ (hμs k).1.isFiniteMeasure
  obtain ⟨μ, φ, hμ_cf, hμ_supp, hμ_mass, hφ, hlim⟩ := exists_subseq_tendsto_gWassDist hM hμs
  have := hμ_cf.isFiniteMeasure
  refine ⟨μ, hμ_cf, hμ_supp, hμ_mass, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 : k ≥ N₁ := (le_max_left N₁ N₂).trans hk
  have h2 : gWassDist (μs (φ k)) μ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (gWassDist_nonneg _ _)] using
      hN₂ k ((le_max_right N₁ N₂).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gWassDist_nonneg _ _)]
  linarith [hN₁ k hk1 (φ k) (hk1.trans (hφ.id_le k)),
    gWassDist_triangle continuous_edist.measurable (μs k) (μs (φ k)) μ]

/-! ### 4. Arzelà–Ascoli and diagonal extraction for `ℝ^m × 𝓜(ℝ^n)` curves -/

private theorem exists_diag_strictMono {P : ℕ → (ℕ → ℕ) → Prop}
    (hcomp : ∀ j φ ψ, StrictMono φ → StrictMono ψ → P j φ → P j (φ ∘ ψ))
    (hshift : ∀ j φ, StrictMono φ → P j (fun d ↦ φ (d + j)) → P j φ)
    (hstep : ∀ j φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P j (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P j φ := by
  let build : ℕ → {f : ℕ → ℕ // StrictMono f} := Nat.rec
    ⟨Classical.choose (hstep 0 id strictMono_id),
      (Classical.choose_spec (hstep 0 id strictMono_id)).1⟩
    fun j prev ↦ ⟨prev.1 ∘ Classical.choose (hstep (j + 1) prev.1 prev.2),
      prev.2.comp (Classical.choose_spec (hstep (j + 1) prev.1 prev.2)).1⟩
  have hbuild_P : ∀ j, P j (build j).1
    | 0 => (Classical.choose_spec (hstep 0 id strictMono_id)).2
    | j + 1 => (Classical.choose_spec (hstep (j + 1) (build j).1 (build j).2)).2
  let step : (j : ℕ) → {ψ : ℕ → ℕ // StrictMono ψ ∧ (build (j + 1)).1 = (build j).1 ∘ ψ} :=
    fun j ↦ ⟨Classical.choose (hstep (j + 1) (build j).1 (build j).2),
      (Classical.choose_spec (hstep (j + 1) (build j).1 (build j).2)).1, rfl⟩
  let diag : ℕ → ℕ := fun k ↦ (build k).1 k
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [diag]; rw [(step k).2.2, Function.comp_apply]
    exact (build k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) ((step k).2.1.id_le (k + 1)))
  refine ⟨diag, hdiag_mono, fun j ↦ ?_⟩
  let compFrom : (d : ℕ) → {α : ℕ → ℕ // StrictMono α ∧ (build (j + d)).1 = (build j).1 ∘ α} :=
    Nat.rec ⟨id, strictMono_id, rfl⟩ fun d prev ↦
      ⟨prev.1 ∘ (step (j + d)).1, prev.2.1.comp (step (j + d)).2.1,
        ((step (j + d)).2.2).trans (congrArg (· ∘ (step (j + d)).1) prev.2.2)⟩
  let tail : ℕ → ℕ := fun d ↦ (compFrom d).1 (j + d)
  have htail_mono : StrictMono tail := strictMono_nat_of_lt_succ fun d ↦
    (compFrom d).2.1 (lt_of_lt_of_le (Nat.lt_succ_self (j + d))
      ((step (j + d)).2.1.id_le (j + d + 1)))
  have htail_eq : (fun d ↦ diag (d + j)) = (build j).1 ∘ tail :=
    funext fun d ↦ by rw [Nat.add_comm d j]; exact congrFun (compFrom d).2.2 (j + d)
  exact hshift j diag hdiag_mono
    (htail_eq ▸ hcomp j (build j).1 tail (build j).2 htail_mono (hbuild_P j))

private theorem exists_grid_approx {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc 0 T, ∃ a ≤ N, |t - ((a : ℝ) / (N : ℝ)) * T| < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  let M := max N 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hT_div : T / (M : ℝ) < δ := (div_lt_iff₀ hM_real).mpr <| by
    linarith [(div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr (le_max_left N 1)))]
  refine ⟨M, hM_pos, fun t ht ↦ ?_⟩
  rcases hT.eq_or_lt with rfl | hTpos
  · exact ⟨0, Nat.zero_le _, by simpa [le_antisymm ht.2 ht.1] using hδ⟩
  · let a := Nat.floor (t / T * (M : ℝ))
    have hnn : 0 ≤ t / T * (M : ℝ) := mul_nonneg (div_nonneg ht.1 hTpos.le) hM_real.le
    have hleM : t / T * (M : ℝ) ≤ (M : ℝ) := by
      have : t / T ≤ 1 := (div_le_one hTpos).mpr ht.2; nlinarith
    refine ⟨a, Nat.floor_le_of_le (by exact_mod_cast hleM), ?_⟩
    have hdiff_nn : 0 ≤ t - ((a : ℝ) / (M : ℝ)) * T := by
      linarith [(le_div_iff₀ hTpos).mp ((div_le_iff₀ hM_real).mpr (Nat.floor_le hnn))]
    have hdiff_lt : t - ((a : ℝ) / (M : ℝ)) * T < T / (M : ℝ) := by
      have h2 := (div_lt_iff₀ hTpos).mp
        ((lt_div_iff₀ hM_real).mpr (Nat.lt_floor_add_one (t / T * (M : ℝ))))
      have h3 : (((a : ℝ) + 1) / (M : ℝ)) * T = ((a : ℝ) / (M : ℝ)) * T + T / (M : ℝ) := by ring
      linarith
    rw [abs_of_nonneg hdiff_nn]; exact hdiff_lt.trans hT_div

private theorem tendsto_stateDist_of_components {m n : ℕ} {ps : ℕ → Euc m × Measure (Euc n)}
    {x : Euc m} {μ : Measure (Euc n)}
    (hx : Tendsto (fun k ↦ (ps k).1) atTop (𝓝 x))
    (hμ : Tendsto (fun k ↦ gWassDist (ps k).2 μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ stateDist (ps k) (x, μ)) atTop (𝓝 0) := by
  have hx' : Tendsto (fun k ↦ ‖(ps k).1 - x‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (continuous_norm.tendsto (x - x)).comp (hx.sub tendsto_const_nhds)
  simpa [stateDist_def] using hx'.add hμ

private theorem lip_mul_lt_div_three {L ε d : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hd : d < ε / (3 * (L + 1))) : L * d < ε / 3 := by
  have h1 : 0 < L + 1 := by linarith
  have h2 : L * d < (L + 1) * (ε / (3 * (L + 1))) :=
    (mul_le_mul_of_nonneg_left hd.le hL).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by positivity)))
  exact h2.trans_eq (by field_simp)

/-- Arzelà–Ascoli uniform subsequence extraction for uniformly bounded, uniformly `L`-Lipschitz
curves in `ℝ^m × 𝓜(ℝ^n)` with respect to `stateDist`. -/
theorem exists_subseq_tendsto_uniformly_stateDist {m n : ℕ} {T R M L : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {u : ℕ → ℝ → Euc m × Measure (Euc n)}
    (hu_bd : ∀ k, ∀ t ∈ Icc 0 T,
      IsCompactFiniteMeasure (u k t).2 ∧ ‖(u k t).1‖ ≤ M ∧
      (u k t).2.support ⊆ Metric.closedBall 0 R ∧ (u k t).2.real univ ≤ M)
    (hu_lip : ∀ k, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, stateDist (u k t) (u k s) ≤ L * |t - s|) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → Euc m × Measure (Euc n)),
      StrictMono φ ∧
      (∀ t ∈ Icc 0 T,
        IsCompactFiniteMeasure (v t).2 ∧ ‖(v t).1‖ ≤ M ∧
        (v t).2.support ⊆ Metric.closedBall 0 R ∧ (v t).2.real univ ≤ M) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, stateDist (v t) (v s) ≤ L * |t - s|) ∧
      (∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T, stateDist (u (φ k) t) (v t) < ε) := by
  let fi := fun k t ht ↦ (hu_bd k t ht).1.isFiniteMeasure
  let q : ℕ → ℝ := fun j ↦
    let ab := Nat.unpair j
    if ab.1 ≤ ab.2 ∧ 0 < ab.2 then ((ab.1 : ℝ) / (ab.2 : ℝ)) * T else 0
  have hq_mem : ∀ j, q j ∈ Icc 0 T := fun j ↦ by
    dsimp only [q]; split_ifs with h
    · refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hT, ?_⟩
      have : ((Nat.unpair j).1 : ℝ) / ((Nat.unpair j).2 : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr h.2)).mpr (Nat.cast_le.mpr h.1)
      nlinarith
    · exact ⟨le_rfl, hT⟩
  have hq_dense : ∀ t ∈ Icc 0 T, ∀ δ > (0 : ℝ), ∃ j : ℕ, |t - q j| < δ := fun t ht δ hδ ↦ by
    obtain ⟨N, hNpos, hgrid⟩ := exists_grid_approx hT hδ; obtain ⟨a, haN, hdist⟩ := hgrid t ht
    exact ⟨Nat.pair a N, by
      dsimp only [q]; rw [Nat.unpair_pair, ite_eq_left_iff.mpr fun h ↦ absurd ⟨haN, hNpos⟩ h]
      exact hdist⟩
  let P : ℕ → (ℕ → ℕ) → Prop := fun j φ ↦
    ∃ p : Euc m × Measure (Euc n), IsCompactFiniteMeasure p.2 ∧
      Tendsto (fun k ↦ stateDist (u (φ k) (q j)) p) atTop (𝓝 0)
  obtain ⟨φ, hφ, hφ_q⟩ := exists_diag_strictMono (P := P)
    (fun j φ ψ _ hψ ⟨p, hp, hlim⟩ ↦ ⟨p, hp, hlim.comp hψ.tendsto_atTop⟩)
    (fun j φ _ ⟨p, hp, hlim⟩ ↦ ⟨p, hp, (tendsto_add_atTop_iff_nat j).mp hlim⟩)
    (fun j φ _ ↦ by
      obtain ⟨x, _, ψ₁, hψ₁, hx_lim⟩ := (isCompact_closedBall (0 : Euc m) M).tendsto_subseq
        (fun k ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (hu_bd (φ k) (q j) (hq_mem j)).2.1)
      obtain ⟨μ, ψ₂, hμ_cf, _, _, hψ₂, hμ_lim⟩ := exists_subseq_tendsto_gWassDist hM
        (μs := fun k ↦ (u (φ (ψ₁ k)) (q j)).2) fun k ↦
          let hb := hu_bd (φ (ψ₁ k)) (q j) (hq_mem j); ⟨hb.1, hb.2.2.1, hb.2.2.2⟩
      exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, (x, μ), hμ_cf,
        tendsto_stateDist_of_components (hx_lim.comp hψ₂.tendsto_atTop) hμ_lim⟩)
  have hcauchy_all : ∀ t ∈ Icc 0 T, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ k ≥ N,
      stateDist (u (φ i) t) (u (φ k) t) < ε := fun t ht ε hε ↦ by
    obtain ⟨j, hj⟩ := hq_dense t ht (ε / (3 * (L + 1))) (by positivity)
    obtain ⟨p, hp_cf, hp_lim⟩ := hφ_q j; have := hp_cf.isFiniteMeasure
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_lim (ε / 6) (by positivity)
    refine ⟨N, fun i hi k hk ↦ ?_⟩
    have := fi (φ i) t ht; have := fi (φ k) t ht
    have := fi (φ i) (q j) (hq_mem j); have := fi (φ k) (q j) (hq_mem j)
    have h3 : stateDist (u (φ i) (q j)) p < ε / 6 := by
      simpa [Real.dist_eq, abs_of_nonneg (stateDist_nonneg _ _)] using hN i hi
    have h4 : stateDist (u (φ k) (q j)) p < ε / 6 := by
      simpa [Real.dist_eq, abs_of_nonneg (stateDist_nonneg _ _)] using hN k hk
    have htri3 := stateDist_triangle (u (φ i) (q j)) p (u (φ k) (q j))
    rw [stateDist_comm p (u (φ k) (q j))] at htri3
    linarith [hu_lip (φ i) t ht (q j) (hq_mem j),
      abs_sub_comm (q j) t ▸ hu_lip (φ k) (q j) (hq_mem j) t ht,
      lip_mul_lt_div_three hL hε hj,
      stateDist_triangle (u (φ i) t) (u (φ i) (q j)) (u (φ k) t),
      stateDist_triangle (u (φ i) (q j)) (u (φ k) (q j)) (u (φ k) t)]
  have hex_lim : ∀ t ∈ Icc 0 T, ∃ p : Euc m × Measure (Euc n),
      IsCompactFiniteMeasure p.2 ∧ ‖p.1‖ ≤ M ∧
      p.2.support ⊆ Metric.closedBall 0 R ∧ p.2.real univ ≤ M ∧
      Tendsto (fun k ↦ stateDist (u (φ k) t) p) atTop (𝓝 0) := fun t ht ↦ by
    have hc_x : CauchySeq (fun k ↦ (u (φ k) t).1) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy_all t ht ε hε
      refine ⟨N, fun i hi k hk ↦ ?_⟩
      have h := hN i hi k hk; rw [stateDist_def] at h
      rw [dist_eq_norm]; linarith [gWassDist_nonneg (u (φ i) t).2 (u (φ k) t).2]
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hc_x
    have hx_norm : ‖x‖ ≤ M := le_of_tendsto ((continuous_norm.tendsto x).comp hx_lim)
      (Eventually.of_forall fun k ↦ (hu_bd (φ k) t ht).2.1)
    obtain ⟨μ, hμ_cf, hμ_supp, hμ_mass, hμ_lim⟩ := exists_limit_of_cauchy_gWassDist hM
      (μs := fun k ↦ (u (φ k) t).2)
      (fun k ↦ let hb := hu_bd (φ k) t ht; ⟨hb.1, hb.2.2.1, hb.2.2.2⟩) fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hcauchy_all t ht ε hε
        refine ⟨N, fun i hi k hk ↦ ?_⟩
        have h := hN i hi k hk; rw [stateDist_def] at h
        linarith [norm_nonneg ((u (φ i) t).1 - (u (φ k) t).1)]
    exact ⟨(x, μ), hμ_cf, hx_norm, hμ_supp, hμ_mass,
      tendsto_stateDist_of_components hx_lim hμ_lim⟩
  classical
  let v : ℝ → Euc m × Measure (Euc n) := fun t ↦
    if ht : t ∈ Icc 0 T then Classical.choose (hex_lim t ht) else (0, 0)
  have hv_spec : ∀ t (ht : t ∈ Icc 0 T),
      IsCompactFiniteMeasure (v t).2 ∧ ‖(v t).1‖ ≤ M ∧
      (v t).2.support ⊆ Metric.closedBall 0 R ∧ (v t).2.real univ ≤ M ∧
      Tendsto (fun k ↦ stateDist (u (φ k) t) (v t)) atTop (𝓝 0) := fun t ht ↦ by
    have hv_eq : v t = Classical.choose (hex_lim t ht) := by dsimp only [v]; split_ifs; rfl
    rw [hv_eq]; exact Classical.choose_spec (hex_lim t ht)
  have hv_lip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, stateDist (v t) (v s) ≤ L * |t - s| := by
    intro t ht s hs
    have := (hv_spec t ht).1.isFiniteMeasure; have := (hv_spec s hs).1.isFiniteMeasure
    refine ge_of_tendsto (by simpa using
        ((hv_spec t ht).2.2.2.2.add tendsto_const_nhds).add (hv_spec s hs).2.2.2.2)
      (Eventually.of_forall fun k ↦ ?_)
    have := fi (φ k) t ht; have := fi (φ k) s hs
    have h1 := stateDist_triangle (v t) (u (φ k) t) (v s)
    rw [stateDist_comm (v t) (u (φ k) t)] at h1
    linarith [hu_lip (φ k) t ht s hs, stateDist_triangle (u (φ k) t) (u (φ k) s) (v s)]
  refine ⟨φ, v, hφ, fun t ht ↦ ⟨(hv_spec t ht).1, (hv_spec t ht).2.1,
    (hv_spec t ht).2.2.1, (hv_spec t ht).2.2.2.1⟩, hv_lip, fun ε hε ↦ ?_⟩
  obtain ⟨N, hNpos, hgrid⟩ := exists_grid_approx hT (by positivity : 0 < ε / (3 * (L + 1)))
  have hgrid_mem : ∀ a : Fin (N + 1), ((a.1 : ℝ) / (N : ℝ)) * T ∈ Icc 0 T := fun a ↦
    ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hT, by
      have : (a.1 : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.2))
      nlinarith⟩
  have hfin_K : ∀ a : Fin (N + 1), ∃ Ka : ℕ, ∀ k ≥ Ka,
      stateDist (u (φ k) (((a.1 : ℝ) / (N : ℝ)) * T))
        (v (((a.1 : ℝ) / (N : ℝ)) * T)) < ε / 3 := fun a ↦ by
    obtain ⟨Ka, hKa⟩ := Metric.tendsto_atTop.mp (hv_spec _ (hgrid_mem a)).2.2.2.2
      (ε / 3) (by positivity)
    exact ⟨Ka, fun k hk ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (stateDist_nonneg _ _)] using hKa k hk⟩
  choose Ka hKa using hfin_K
  refine ⟨Finset.univ.sup Ka, fun k hk t ht ↦ ?_⟩
  obtain ⟨a, haN, ha_dist⟩ := hgrid t ht
  let af : Fin (N + 1) := ⟨a, Nat.lt_succ_of_le haN⟩
  set ta := ((af.1 : ℝ) / (N : ℝ)) * T
  have hta_mem : ta ∈ Icc 0 T := hgrid_mem af
  have := fi (φ k) t ht; have := fi (φ k) ta hta_mem
  have := (hv_spec ta hta_mem).1.isFiniteMeasure; have := (hv_spec t ht).1.isFiniteMeasure
  linarith [hu_lip (φ k) t ht ta hta_mem,
    hKa af k ((Finset.le_sup (Finset.mem_univ af)).trans hk),
    abs_sub_comm ta t ▸ hv_lip ta hta_mem t ht,
    lip_mul_lt_div_three hL hε ha_dist,
    stateDist_triangle (u (φ k) t) (u (φ k) ta) (v t),
    stateDist_triangle (u (φ k) ta) (v ta) (v t)]

/-- Countable-family diagonal Arzelà–Ascoli extraction for `ℝ^m × 𝓜(ℝ^n)` curves: extracts a single
strictly increasing subsequence along which every curve family converges uniformly on `[0, T]` in
`stateDist`. -/
theorem exists_diag_subseq_tendsto_uniformly_stateDist {m n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {R M L : ℕ → ℝ} {N : ℕ → ℕ} (hM : ∀ j, 0 ≤ M j) (hL : ∀ j, 0 ≤ L j)
    {u : ℕ → ℕ → ℝ → Euc m × Measure (Euc n)}
    (hu_bd : ∀ j, ∀ k ≥ N j, ∀ t ∈ Icc 0 T,
      IsCompactFiniteMeasure (u j k t).2 ∧ ‖(u j k t).1‖ ≤ M j ∧
      (u j k t).2.support ⊆ Metric.closedBall 0 (R j) ∧ (u j k t).2.real univ ≤ M j)
    (hu_lip : ∀ j, ∀ k ≥ N j, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      stateDist (u j k t) (u j k s) ≤ L j * |t - s|) :
    ∃ (φ : ℕ → ℕ) (v : ℕ → ℝ → Euc m × Measure (Euc n)),
      StrictMono φ ∧
      (∀ j, ∀ t ∈ Icc 0 T,
        IsCompactFiniteMeasure (v j t).2 ∧ ‖(v j t).1‖ ≤ M j ∧
        (v j t).2.support ⊆ Metric.closedBall 0 (R j) ∧ (v j t).2.real univ ≤ M j) ∧
      (∀ j, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, stateDist (v j t) (v j s) ≤ L j * |t - s|) ∧
      (∀ j, ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
        stateDist (u j (φ k) t) (v j t) < ε) := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun j φ ↦
    ∃ v : ℝ → Euc m × Measure (Euc n),
      (∀ t ∈ Icc 0 T,
        IsCompactFiniteMeasure (v t).2 ∧ ‖(v t).1‖ ≤ M j ∧
        (v t).2.support ⊆ Metric.closedBall 0 (R j) ∧ (v t).2.real univ ≤ M j) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, stateDist (v t) (v s) ≤ L j * |t - s|) ∧
      (∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T, stateDist (u j (φ k) t) (v t) < ε)
  obtain ⟨φ, hφ, hP⟩ := exists_diag_strictMono (P := P)
    (fun j φ ψ _ hψ ⟨v, hb, hl, hu⟩ ↦ ⟨v, hb, hl, fun ε hε ↦
      let ⟨K, hK⟩ := hu ε hε; ⟨K, fun k hk t ht ↦ hK (ψ k) (hk.trans (hψ.id_le k)) t ht⟩⟩)
    (fun j φ _ ⟨v, hb, hl, hu⟩ ↦ ⟨v, hb, hl, fun ε hε ↦
      let ⟨K, hK⟩ := hu ε hε
      ⟨j + K, fun k hk t ht ↦ by
        simpa [show (k - j) + j = k by omega] using hK (k - j) (by omega) t ht⟩⟩)
    (fun j φ hφ ↦ by
      have hge : ∀ k, φ (k + N j) ≥ N j := fun k ↦ (Nat.le_add_left (N j) k).trans (hφ.id_le _)
      obtain ⟨ψ', v, hψ', hb, hl, hu⟩ := exists_subseq_tendsto_uniformly_stateDist
        hT (hM j) (hL j)
        (fun k t ht ↦ hu_bd j (φ (k + N j)) (hge k) t ht)
        (fun k t ht s hs ↦ hu_lip j (φ (k + N j)) (hge k) t ht s hs)
      exact ⟨fun k ↦ ψ' k + N j, fun _ _ hab ↦ Nat.add_lt_add_right (hψ' hab) (N j),
        v, hb, hl, hu⟩)
  choose v hv_bd hv_lip hv_unif using hP
  exact ⟨φ, v, hφ, hv_bd, hv_lip, hv_unif⟩

end

end Papers.arxiv_2203_14515

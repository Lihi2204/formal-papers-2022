module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Basic
public import Papers.arxiv_2206_07588.Hilbert
public import Papers.arxiv_2206_07588.WeakConvergenceKME
public import Papers.arxiv_2206_07588.WeakEmbeddingLCH
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import PaperLib.MeasureTheory.OptimalTransport.SymmetricEmpirical
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.MeasureTheory.Constructions.OpenSection
import PaperLib.MeasureTheory.Covering.ClosedBallAverage
import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Polish

/-!
# Characteristic Kernels on Sets of Measures and Kernels

This module formalizes Section 5 of Ziegel, Ginsbourger, and Dümbgen
(arXiv:2206.07588v1):

- **Borel isomorphism / Lusin–Suslin pullback criterion**:
  `polishHilbertMapKernel_isIntegrallyStrictlyPosDef`, showing that
  $k(x, x') = \varphi(\|T(x) - T(x')\|_H^2)$ is integrally strictly positive definite with
  respect to $\mathcal{M}(\mathcal{X})$ whenever $\mathcal{X}$ is Polish, $H$ is a separable
  Hilbert space, $T : \mathcal{X} \to H$ is measurable and injective, and
  $\varphi \in \Phi_\infty^+$.
- **Deep kernels on spaces of measures**:
  `deepMeasureKernel_isIntegrallyStrictlyPosDef_prob` (for locally compact Hausdorff spaces via
  weak-convergence metrization / topological embedding into $H_{k_1}$),
  `deepMeasureKernel_isIntegrallyStrictlyPosDef_prob_of_polish`, and
  `deepMeasureKernel_isIntegrallyStrictlyPosDef_finite` (for Polish spaces).
- **Fourier transform $L^2(\lambda)$-kernels on $\mathcal{M}_1(\mathbb{R}^d)$**:
  `fourierL2Kernel_isIntegrallyStrictlyPosDef`.
- **Examples 5.1–5.3**: `mongeWassersteinKernel_isIntegrallyStrictlyPosDef` (Monge embedding on
  Wasserstein space), `translationInvariantKernel_isIntegrallyStrictlyPosDef_of_isClosed` and
  `translationInvariantKernel_isIntegrallyStrictlyPosDef` (Bochner translation-invariant kernels
  `\label{ex:transinv}`), and `radialKernelSpace_isIntegrallyStrictlyPosDef` (radial kernels).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2206_07588

/-! ### Pullback along measurable embeddings and Proposition 5.2 -/

section Pullback

private theorem isIntegrallyStrictlyPosDef_comp_measurableEmbedding
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → Y} (hT : MeasurableEmbedding T)
    {kY : Y → Y → ℝ} (hkY_meas : Measurable (Function.uncurry kY))
    {C : ℝ} (hkY_bd : ∀ u v : Y, |kY u v| ≤ C)
    (hkY_ispd : IsIntegrallyStrictlyPosDef kY Set.univ) :
    IsIntegrallyStrictlyPosDef (fun x x' : X ↦ kY (T x) (T x')) Set.univ := by
  intro μ _ hμ_ne
  let P : Measure X := posPart μ
  let Q : Measure X := negPart μ
  let TP : Measure Y := P.map T
  let TQ : Measure Y := Q.map T
  have hTP_fin : IsFiniteMeasure TP := Measure.isFiniteMeasure_map P T
  have hTQ_fin : IsFiniteMeasure TQ := Measure.isFiniteMeasure_map Q T
  let Tμ : SignedMeasure Y := signedDiff TP TQ
  have h_pair_map (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      (∫ u : Y, ∫ v : Y, kY u v ∂(m₂.map T) ∂(m₁.map T)) =
        ∫ x : X, ∫ x' : X, kY (T x) (T x') ∂m₂ ∂m₁ := by
    have hkY_int_v (u : Y) : Integrable (fun v : Y ↦ kY u v) (m₂.map T) :=
      Integrable.of_bound
        (hkY_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs]; exact hkY_bd u v)
    have hint_u : Integrable (fun u : Y ↦ ∫ v : Y, kY u v ∂(m₂.map T)) (m₁.map T) := by
      refine Integrable.of_bound ?_ (C * (m₂.map T).real Set.univ) (ae_of_all _ fun u ↦ ?_)
      · exact hkY_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · exact (norm_integral_le_of_norm_le_const (C := C)
          (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs]; exact hkY_bd u v)).trans_eq (by ring)
    rw [integral_map hT.measurable.aemeasurable hint_u.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact integral_map hT.measurable.aemeasurable (hkY_int_v (T x)).aestronglyMeasurable
  have hkY_prod : Integrable (Function.uncurry kY) ((TP + TQ).prod (TP + TQ)) :=
    Integrable.of_bound hkY_meas.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hkY_bd p.1 p.2)
  have hkY_in (u : Y) : Integrable (fun v : Y ↦ kY u v) (TP + TQ) :=
    Integrable.of_bound
      (hkY_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs]; exact hkY_bd u v)
  have hkX_meas : Measurable (Function.uncurry fun x x' : X ↦ kY (T x) (T x')) :=
    hkY_meas.comp (hT.measurable.prodMap hT.measurable)
  have hkX_prod : Integrable (Function.uncurry fun x x' : X ↦ kY (T x) (T x'))
      ((P + Q).prod (P + Q)) :=
    Integrable.of_bound hkX_meas.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hkY_bd (T p.1) (T p.2))
  have hkX_in (x : X) : Integrable (fun x' : X ↦ kY (T x) (T x')) (P + Q) :=
    Integrable.of_bound
      (hkX_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (ae_of_all _ fun x' ↦ by rw [Real.norm_eq_abs]; exact hkY_bd (T x) (T x'))
  have heq : signedDoubleIntegral Tμ kY =
      signedDoubleIntegral μ (fun x x' : X ↦ kY (T x) (T x')) := by
    rw [signedDoubleIntegral_signedDiff TP TQ hkY_prod hkY_in]
    have hμ_diff : signedDiff P Q = μ := toSignedMeasure_posPart_sub_negPart μ
    have h_sd : signedDoubleIntegral (signedDiff P Q) (fun x x' : X ↦ kY (T x) (T x')) =
        signedDoubleIntegral μ (fun x x' : X ↦ kY (T x) (T x')) := by
      rw [hμ_diff]
    rw [← h_sd, signedDoubleIntegral_signedDiff P Q hkX_prod hkX_in,
      h_pair_map P P, h_pair_map P Q, h_pair_map Q P, h_pair_map Q Q]
  rw [← heq]
  refine hkY_ispd Tμ (Set.mem_univ Tμ) fun hTμ0 ↦ hμ_ne ?_
  have hTP_eq_TQ : TP = TQ := (signedDiff_eq_zero_iff TP TQ).mp hTμ0
  have hPQ : P = Q := by
    ext B hB
    have hTB : MeasurableSet (T '' B) := hT.measurableSet_image' hB
    have h1 := congr_arg (fun m : Measure Y ↦ m (T '' B)) hTP_eq_TQ
    dsimp only [TP, TQ] at h1
    rw [Measure.map_apply hT.measurable hTB, Measure.map_apply hT.measurable hTB,
      Set.preimage_image_eq B hT.injective] at h1
    exact h1
  exact (eq_zero_iff_posPart_eq_negPart μ).mpr hPQ

/-- **Proposition 5.2** (`\label{prop:genT4_WandD}`, generalizing Wynne and Duncan 2020, Theorem 4):
Let $\mathcal{X}$ be a Polish space, $H$ a separable Hilbert space, $T : \mathcal{X} \to H$ a
measurable and injective mapping, and $\varphi \in \Phi_\infty^+$. Then
$k(x, x') := \varphi(\|T(x) - T(x')\|_H^2)$ is integrally strictly positive definite with respect
to $\mathcal{M}(\mathcal{X})$. -/
theorem polishHilbertMapKernel_isIntegrallyStrictlyPosDef
    {X H : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {T : X → H} (hT_meas : Measurable T) (hT_inj : Function.Injective T)
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef (fun x x' : X ↦ φ (‖T x - T x'‖ ^ 2)) Set.univ := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hT_emb : MeasurableEmbedding T := hT_meas.measurableEmbedding hT_inj
  have hkH_ispd : IsIntegrallyStrictlyPosDef (fun u v : H ↦ φ (‖u - v‖ ^ 2)) Set.univ :=
    radialKernel_isIntegrallyStrictlyPosDef hφ
  have hkH_cont : Continuous (Function.uncurry fun u v : H ↦ φ (‖u - v‖ ^ 2)) := by
    unfold Function.uncurry
    exact hφ.toIsLaplaceKernelProfile.continuousOn.comp_continuous
      ((continuous_fst.sub continuous_snd).norm.pow 2) fun _ ↦ sq_nonneg _
  exact isIntegrallyStrictlyPosDef_comp_measurableEmbedding hT_emb hkH_cont.measurable
    (C := φ 0) (fun u v ↦ by
      have h := hφ.toIsLaplaceKernelProfile.nonneg_and_le_zero (sq_nonneg ‖u - v‖)
      rw [abs_of_nonneg h.1]
      exact h.2)
    hkH_ispd

private theorem polishHilbertMapKernel_of_continuous
    {X H : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {T : X → H} (hT_cont : Continuous T) (hT_inj : Function.Injective T)
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef (fun x x' : X ↦ φ (‖T x - T x'‖ ^ 2)) Set.univ := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  exact polishHilbertMapKernel_isIntegrallyStrictlyPosDef hT_cont.measurable hT_inj hφ

end Pullback

/-! ### Theorem 5.1: Deep kernels on spaces of measures -/

section DeepKernels

/-- Deep kernel $k_2(\mu, \nu) := \varphi\big(\int_X \int_X k_1(x, x')\,d(\mu - \nu)(x)\,
d(\mu - \nu)(x')\big)$ on finite measures $\mu, \nu \in \mathcal{M}_+(X)$. -/
noncomputable def deepMeasureKernel {X : Type*} [MeasurableSpace X]
    (k₁ : X → X → ℝ) (φ : ℝ → ℝ) (μ ν : FiniteMeasure X) : ℝ :=
  φ (signedDoubleIntegral (signedDiff (μ : Measure X) (ν : Measure X)) k₁)

private lemma separableSpace_of_dense_range
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : X → H} (hφ_cont : Continuous φ)
    (hφ_dense : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤) :
    TopologicalSpace.SeparableSpace H := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD_count.to_subtype
  let Qset : Set H := Set.range fun c : D →₀ ℚ ↦ c.sum fun d q ↦ (q : ℝ) • φ d.1
  have hQ_count : Qset.Countable := Set.countable_range _
  have hQ_closed_add : ∀ x ∈ closure Qset, ∀ y ∈ closure Qset, x + y ∈ closure Qset := by
    intro x hx y hy
    rw [Metric.mem_closure_iff] at hx hy ⊢
    intro ε hε
    obtain ⟨qx, ⟨cx, rfl⟩, hqx⟩ := hx (ε / 2) (by positivity)
    obtain ⟨qy, ⟨cy, rfl⟩, hqy⟩ := hy (ε / 2) (by positivity)
    refine ⟨(cx + cy).sum fun d q ↦ (q : ℝ) • φ d.1, ⟨cx + cy, rfl⟩, ?_⟩
    have hsum : ((cx + cy).sum fun d q ↦ (q : ℝ) • φ d.1) =
        (cx.sum fun d q ↦ (q : ℝ) • φ d.1) + (cy.sum fun d q ↦ (q : ℝ) • φ d.1) :=
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])
    rw [hsum]
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)
  have hQ_closed_smul : ∀ (a : ℝ) (x : H), x ∈ closure Qset → a • x ∈ closure Qset := by
    intro a x hx
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    obtain ⟨qx, ⟨cx, rfl⟩, hqx⟩ := hx (ε / (2 * (|a| + 1))) (by positivity)
    let M : ℝ := ‖cx.sum fun d q ↦ (q : ℝ) • φ d.1‖ + 1
    have ha_cl : a ∈ closure (Set.range ((↑) : ℚ → ℝ)) :=
      (Rat.denseRange_cast (𝕜 := ℝ)).closure_range ▸ Set.mem_univ a
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := Metric.mem_closure_iff.mp ha_cl (ε / (2 * M)) (by positivity)
    refine ⟨(q₀ • cx).sum fun d q ↦ (q : ℝ) • φ d.1, ⟨q₀ • cx, rfl⟩, ?_⟩
    have hsum : ((q₀ • cx).sum fun d q ↦ (q : ℝ) • φ d.1) =
        (q₀ : ℝ) • (cx.sum fun d q ↦ (q : ℝ) • φ d.1) := by
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
      simp [mul_smul]
    rw [hsum, dist_eq_norm]
    have hsplit : a • x - (q₀ : ℝ) • (cx.sum fun d q ↦ (q : ℝ) • φ d.1) =
        a • (x - cx.sum fun d q ↦ (q : ℝ) • φ d.1) +
        (a - (q₀ : ℝ)) • (cx.sum fun d q ↦ (q : ℝ) • φ d.1) := by
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    calc ‖a • (x - cx.sum fun d q ↦ (q : ℝ) • φ d.1) +
            (a - (q₀ : ℝ)) • (cx.sum fun d q ↦ (q : ℝ) • φ d.1)‖
      _ ≤ ‖a • (x - cx.sum fun d q ↦ (q : ℝ) • φ d.1)‖ +
          ‖(a - (q₀ : ℝ)) • (cx.sum fun d q ↦ (q : ℝ) • φ d.1)‖ := norm_add_le _ _
      _ = |a| * dist x (cx.sum fun d q ↦ (q : ℝ) • φ d.1) +
          dist a (q₀ : ℝ) * ‖cx.sum fun d q ↦ (q : ℝ) • φ d.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, dist_eq_norm, dist_eq_norm]
      _ < (|a| + 1) * (ε / (2 * (|a| + 1))) + (ε / (2 * M)) * M := by
        have hM_pos : 0 < M := by dsimp only [M]; positivity
        refine add_lt_add_of_le_of_lt ?_ ?_
        · have ha : |a| ≤ |a| + 1 := by linarith
          exact (mul_le_mul_of_nonneg_right ha dist_nonneg).trans
            (mul_le_mul_of_nonneg_left hqx.le (by positivity))
        · have hM : ‖cx.sum fun d q ↦ (q : ℝ) • φ d.1‖ < M := by dsimp only [M]; linarith
          calc dist a (q₀ : ℝ) * ‖cx.sum fun d q ↦ (q : ℝ) • φ d.1‖
            _ ≤ (ε / (2 * M)) * ‖cx.sum fun d q ↦ (q : ℝ) • φ d.1‖ :=
              mul_le_mul_of_nonneg_right hq₀.le (norm_nonneg _)
            _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_left hM (by positivity)
      _ = ε := by
        have hM_ne : M ≠ 0 := by dsimp only [M]; positivity
        have h1 : (|a| + 1) * (ε / (2 * (|a| + 1))) = ε / 2 := by field_simp
        have h2 : (ε / (2 * M)) * M = ε / 2 := by field_simp
        linarith
  have hQ_zero : (0 : H) ∈ closure Qset :=
    subset_closure ⟨0, by simp⟩
  let Scl : Submodule ℝ H :=
    { carrier := closure Qset
      add_mem' := fun hx hy ↦ hQ_closed_add _ hx _ hy
      zero_mem' := hQ_zero
      smul_mem' := fun {a x} hx ↦ hQ_closed_smul a x hx }
  have hrange_sub : Set.range φ ⊆ closure Qset := by
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨d, hdD, hdU⟩ := hD_dense.inter_nhds_nonempty
      ((hφ_cont.continuousAt (x := x)).preimage_mem_nhds (Metric.ball_mem_nhds (φ x) hε))
    refine ⟨(Finsupp.single (⟨d, hdD⟩ : D) (1 : ℚ)).sum fun u q ↦ (q : ℝ) • φ u.1,
      ⟨Finsupp.single (⟨d, hdD⟩ : D) 1, rfl⟩, ?_⟩
    rw [Finsupp.sum_single_index (by simp), Rat.cast_one, one_smul, dist_comm]
    exact Metric.mem_ball.mp hdU
  have htop_sub : (⊤ : Submodule ℝ H) ≤ Scl := by
    rw [← hφ_dense]
    exact Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range φ))
      (Submodule.span_le.mpr hrange_sub) (isClosed_closure : IsClosed (Scl : Set H))
  refine ⟨⟨Qset, hQ_count, fun x ↦ ?_⟩⟩
  exact htop_sub (Submodule.mem_top (R := ℝ) (x := x))

private lemma separableSpace_kolmogorovSpace_of_cont
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁)) :
    TopologicalSpace.SeparableSpace hk₁_psd.KolmogorovSpace :=
  separableSpace_of_dense_range
    (Matrix.PosSemidef.continuous_kolmogorovFeature hk₁_psd hk₁_cont)
    (Matrix.PosSemidef.kolmogorovFeature_dense hk₁_psd)

private lemma deepMeasureKernel_eq_norm_sq
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    (φ : ℝ → ℝ) (μ ν : FiniteMeasure X) :
    deepMeasureKernel k₁ φ μ ν =
      φ (‖hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
          hk₁_psd.kernelMeanEmbedding (ν : Measure X)‖ ^ 2) := by
  have : TopologicalSpace.SeparableSpace hk₁_psd.KolmogorovSpace :=
    separableSpace_kolmogorovSpace_of_cont hk₁_psd hk₁_cont
  have : SecondCountableTopology hk₁_psd.KolmogorovSpace :=
    UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopologyEither X hk₁_psd.KolmogorovSpace := ⟨Or.inr inferInstance⟩
  have hdiag (m : Measure X) [IsFiniteMeasure m] :
      Integrable (fun x : X ↦ Real.sqrt (k₁ x x)) m :=
    Integrable.of_bound
      (Real.continuous_sqrt.comp
        (hk₁_cont.comp (continuous_id.prodMk continuous_id))).aestronglyMeasurable
      (Real.sqrt (max C 0))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((hk₁_bd x x).trans (le_max_left _ _))))
  have hfeat (m : Measure X) [IsFiniteMeasure m] : Integrable hk₁_psd.kolmogorovFeature m := by
    refine Integrable.mono' (hdiag m)
      (Matrix.PosSemidef.continuous_kolmogorovFeature hk₁_psd hk₁_cont).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  let σ : SignedMeasure X := signedDiff (μ : Measure X) (ν : Measure X)
  have hσ_tot : Integrable hk₁_psd.kolmogorovFeature (totalVarMeasure σ) :=
    ((hfeat (μ : Measure X)).mono_measure (posPart_signedDiff_le _ _)).add_measure
      ((hfeat (ν : Measure X)).mono_measure (negPart_signedDiff_le _ _))
  have h_emb_eq : signedKernelMeanEmbedding hk₁_psd σ =
      hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
        hk₁_psd.kernelMeanEmbedding (ν : Measure X) := by
    rw [signedKernelMeanEmbedding_def]
    have h_add_meas : posPart σ + (ν : Measure X) = negPart σ + (μ : Measure X) := by
      ext A hA
      have hfin1 : (posPart σ + (ν : Measure X)) A ≠ ⊤ := measure_ne_top _ A
      have hfin2 : (negPart σ + (μ : Measure X)) A ≠ ⊤ := measure_ne_top _ A
      rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
      congr 1
      have h1 := congr_arg (fun s : SignedMeasure X ↦ s A) (toSignedMeasure_posPart_sub_negPart σ)
      have hσA : σ A = (μ : Measure X).real A - (ν : Measure X).real A := by
        simp [σ, signedDiff_apply, Measure.toSignedMeasure_apply_measurable hA, Measure.real]
      rw [hσA] at h1
      simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hA,
        add_apply, ENNReal.toReal_add (measure_ne_top _ A) (measure_ne_top _ A),
        Measure.real] at h1 ⊢
      linarith
    have h_kme_add (m₁ m₂ : Measure X) (hm₁ : Integrable hk₁_psd.kolmogorovFeature m₁)
        (hm₂ : Integrable hk₁_psd.kolmogorovFeature m₂) :
        hk₁_psd.kernelMeanEmbedding (m₁ + m₂) =
          hk₁_psd.kernelMeanEmbedding m₁ + hk₁_psd.kernelMeanEmbedding m₂ := by
      rw [hk₁_psd.kernelMeanEmbedding_def, hk₁_psd.kernelMeanEmbedding_def,
        hk₁_psd.kernelMeanEmbedding_def, integral_add_measure hm₁ hm₂]
    have h1 : hk₁_psd.kernelMeanEmbedding (posPart σ) +
        hk₁_psd.kernelMeanEmbedding (ν : Measure X) =
        hk₁_psd.kernelMeanEmbedding (negPart σ) +
        hk₁_psd.kernelMeanEmbedding (μ : Measure X) := by
      rw [← h_kme_add (posPart σ) (ν : Measure X)
            ((hfeat (μ : Measure X)).mono_measure (posPart_signedDiff_le _ _)) (hfeat _),
          ← h_kme_add (negPart σ) (μ : Measure X)
            ((hfeat (ν : Measure X)).mono_measure (negPart_signedDiff_le _ _)) (hfeat _),
          h_add_meas]
    rw [add_comm (hk₁_psd.kernelMeanEmbedding (negPart σ))] at h1
    exact sub_eq_sub_iff_add_eq_add.mpr h1
  unfold deepMeasureKernel
  rw [← norm_signedKernelMeanEmbedding_sq hk₁_psd hσ_tot, h_emb_eq]

private lemma kernelMeanEmbedding_finite_injective
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    (hk₁_ispd : IsIntegrallyStrictlyPosDef k₁ Set.univ) :
    Function.Injective
      (fun μ : FiniteMeasure X ↦ hk₁_psd.kernelMeanEmbedding (μ : Measure X)) := by
  have : TopologicalSpace.SeparableSpace hk₁_psd.KolmogorovSpace :=
    separableSpace_kolmogorovSpace_of_cont hk₁_psd hk₁_cont
  have : SecondCountableTopology hk₁_psd.KolmogorovSpace :=
    UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopologyEither X hk₁_psd.KolmogorovSpace := ⟨Or.inr inferInstance⟩
  intro μ ν h_eq
  dsimp only at h_eq
  have h_norm : ‖hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
      hk₁_psd.kernelMeanEmbedding (ν : Measure X)‖ ^ 2 = 0 := by
    rw [h_eq, sub_self, norm_zero, sq, mul_zero]
  have hdiag (m : Measure X) [IsFiniteMeasure m] :
      Integrable (fun x : X ↦ Real.sqrt (k₁ x x)) m :=
    Integrable.of_bound
      (Real.continuous_sqrt.comp
        (hk₁_cont.comp (continuous_id.prodMk continuous_id))).aestronglyMeasurable
      (Real.sqrt (max C 0))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((hk₁_bd x x).trans (le_max_left _ _))))
  have hfeat (m : Measure X) [IsFiniteMeasure m] : Integrable hk₁_psd.kolmogorovFeature m := by
    refine Integrable.mono' (hdiag m)
      (Matrix.PosSemidef.continuous_kolmogorovFeature hk₁_psd hk₁_cont).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  let σ : SignedMeasure X := signedDiff (μ : Measure X) (ν : Measure X)
  have hσ_tot : Integrable hk₁_psd.kolmogorovFeature (totalVarMeasure σ) :=
    ((hfeat (μ : Measure X)).mono_measure (posPart_signedDiff_le _ _)).add_measure
      ((hfeat (ν : Measure X)).mono_measure (negPart_signedDiff_le _ _))
  have h_emb_eq : signedKernelMeanEmbedding hk₁_psd σ =
      hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
        hk₁_psd.kernelMeanEmbedding (ν : Measure X) := by
    rw [signedKernelMeanEmbedding_def]
    have h_add_meas : posPart σ + (ν : Measure X) = negPart σ + (μ : Measure X) := by
      ext A hA
      have hfin1 : (posPart σ + (ν : Measure X)) A ≠ ⊤ := measure_ne_top _ A
      have hfin2 : (negPart σ + (μ : Measure X)) A ≠ ⊤ := measure_ne_top _ A
      rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
      congr 1
      have h1 := congr_arg (fun s : SignedMeasure X ↦ s A) (toSignedMeasure_posPart_sub_negPart σ)
      have hσA : σ A = (μ : Measure X).real A - (ν : Measure X).real A := by
        simp [σ, signedDiff_apply, Measure.toSignedMeasure_apply_measurable hA, Measure.real]
      rw [hσA] at h1
      simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hA,
        add_apply, ENNReal.toReal_add (measure_ne_top _ A) (measure_ne_top _ A),
        Measure.real] at h1 ⊢
      linarith
    have h_kme_add (m₁ m₂ : Measure X) (hm₁ : Integrable hk₁_psd.kolmogorovFeature m₁)
        (hm₂ : Integrable hk₁_psd.kolmogorovFeature m₂) :
        hk₁_psd.kernelMeanEmbedding (m₁ + m₂) =
          hk₁_psd.kernelMeanEmbedding m₁ + hk₁_psd.kernelMeanEmbedding m₂ := by
      rw [hk₁_psd.kernelMeanEmbedding_def, hk₁_psd.kernelMeanEmbedding_def,
        hk₁_psd.kernelMeanEmbedding_def, integral_add_measure hm₁ hm₂]
    have h1 : hk₁_psd.kernelMeanEmbedding (posPart σ) +
        hk₁_psd.kernelMeanEmbedding (ν : Measure X) =
        hk₁_psd.kernelMeanEmbedding (negPart σ) +
        hk₁_psd.kernelMeanEmbedding (μ : Measure X) := by
      rw [← h_kme_add (posPart σ) (ν : Measure X)
            ((hfeat (μ : Measure X)).mono_measure (posPart_signedDiff_le _ _)) (hfeat _),
          ← h_kme_add (negPart σ) (μ : Measure X)
            ((hfeat (ν : Measure X)).mono_measure (negPart_signedDiff_le _ _)) (hfeat _),
          h_add_meas]
    rw [add_comm (hk₁_psd.kernelMeanEmbedding (negPart σ))] at h1
    exact sub_eq_sub_iff_add_eq_add.mpr h1
  have h_sd0 : signedDoubleIntegral σ k₁ = 0 := by
    rw [← norm_signedKernelMeanEmbedding_sq hk₁_psd hσ_tot, h_emb_eq, h_norm]
  have hσ0 : σ = 0 := by
    by_contra hne
    exact (hk₁_ispd σ (Set.mem_univ σ) hne).ne' h_sd0
  exact Subtype.ext ((signedDiff_eq_zero_iff (μ : Measure X) (ν : Measure X)).mp hσ0)

private lemma kernelMeanEmbedding_prob_injective
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    (hk₁_ispd : IsIntegrallyStrictlyPosDef k₁ Set.univ) :
    Function.Injective
      (fun μ : ProbabilityMeasure X ↦ hk₁_psd.kernelMeanEmbedding (μ : Measure X)) := by
  intro μ ν h_eq
  have hfin := kernelMeanEmbedding_finite_injective hk₁_psd hk₁_cont hk₁_bd hk₁_ispd
    (a₁ := μ.toFiniteMeasure) (a₂ := ν.toFiniteMeasure) h_eq
  exact Subtype.ext (congrArg FiniteMeasure.toMeasure hfin)

/-- **Theorem 5.1, Part 1** (`\label{thm:deepkernelM1}`, locally compact case):
Let $\mathcal{X}$ be a second-countable locally compact Hausdorff space, $k_1$ a continuous
bounded kernel integrally strictly positive definite with respect to $\mathcal{M}(\mathcal{X})$
such that $k_1(y, \cdot) \in C_0(\mathcal{X})$ for all $y \in \mathcal{X}$, and
$\varphi \in \Phi_\infty^+$. Then the deep kernel
$k_2(\mu, \nu) = \varphi(\iint k_1\,d(\mu-\nu)\,d(\mu-\nu))$ is integrally strictly positive
definite with respect to $\mathcal{M}(\mathcal{M}_1(\mathcal{X}))$. -/
theorem deepMeasureKernel_isIntegrallyStrictlyPosDef_prob
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    (hk₁_ispd : IsIntegrallyStrictlyPosDef k₁ Set.univ)
    (hc₀ : ∀ y : X, Tendsto (fun x : X ↦ k₁ y x) (cocompact X) (𝓝 0))
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun μ ν : ProbabilityMeasure X ↦ deepMeasureKernel k₁ φ μ.toFiniteMeasure ν.toFiniteMeasure)
      Set.univ := by
  have : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : TopologicalSpace.SeparableSpace hk₁_psd.KolmogorovSpace :=
    separableSpace_kolmogorovSpace_of_cont hk₁_psd hk₁_cont
  have : PolishSpace X := by
    obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
    let B_comp : Set (Set X) := { U ∈ B | IsCompact (closure U) }
    have hBc_count : B_comp.Countable := hB_count.mono fun _ h ↦ h.1
    have : Countable B_comp := hBc_count.to_subtype
    let ℬ : Set (Set (OnePoint X)) :=
      (((↑) : X → OnePoint X) '' ·) '' B ∪
        Set.range (fun F : Finset B_comp ↦
          (((↑) : X → OnePoint X) '' (⋃ u ∈ F, closure (u.1 : Set X)))ᶜ)
    have hℬ_count : ℬ.Countable :=
      (hB_count.image _).union (Set.countable_range _)
    have hℬ_open : ∀ W ∈ ℬ, IsOpen W := by
      rintro W (⟨U, hU, rfl⟩ | ⟨F, rfl⟩)
      · exact OnePoint.isOpenEmbedding_coe.isOpenMap U (hB_basis.isOpen hU)
      · refine (OnePoint.isClosed_image_coe.mpr ⟨?_, ?_⟩).isOpen_compl
        · exact F.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
        · exact F.isCompact_biUnion fun u _ ↦ u.2.2
    have hℬ_nhds : ∀ (z : OnePoint X) (V : Set (OnePoint X)),
        z ∈ V → IsOpen V → ∃ W ∈ ℬ, z ∈ W ∧ W ⊆ V := by
      intro z V hzV hV_open
      induction z using OnePoint.rec with
      | infty =>
        have hV_nhds : V ∈ 𝓝 (OnePoint.infty : OnePoint X) := hV_open.mem_nhds hzV
        rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map,
          coclosedCompact_eq_cocompact, Filter.hasBasis_cocompact.mem_iff] at hV_nhds
        obtain ⟨⟨K, hK_comp, hK_sub⟩, _⟩ := hV_nhds
        have h_cover (x : X) (hxK : x ∈ K) :
            ∃ u : B_comp, x ∈ (u.1 : Set X) := by
          obtain ⟨N, hN_comp, hN_nhds⟩ := exists_compact_mem_nhds x
          obtain ⟨U, hU_B, hxU, hUN⟩ := hB_basis.mem_nhds_iff.mp hN_nhds
          exact ⟨⟨U, hU_B, hN_comp.of_isClosed_subset isClosed_closure
            (closure_minimal hUN hN_comp.isClosed)⟩, hxU⟩
        obtain ⟨F, hKF⟩ := hK_comp.elim_finite_subcover
          (fun u : B_comp ↦ (u.1 : Set X))
          (fun u ↦ hB_basis.isOpen u.2.1)
          fun x hxK ↦ Set.mem_iUnion.mpr ⟨(h_cover x hxK).choose, (h_cover x hxK).choose_spec⟩
        refine ⟨(((↑) : X → OnePoint X) '' (⋃ w ∈ F, closure (w.1 : Set X)))ᶜ,
          Or.inr ⟨F, rfl⟩, ?_, ?_⟩
        · simp
        · intro w hw
          induction w using OnePoint.rec with
          | infty => exact hzV
          | coe x =>
            apply hK_sub
            rw [Set.mem_compl_iff] at hw ⊢
            intro hxK
            apply hw
            obtain ⟨u, huF, hxu⟩ := Set.mem_iUnion₂.mp (hKF hxK)
            exact ⟨x, Set.mem_biUnion huF (subset_closure hxu), rfl⟩
      | coe x =>
        have hxV : ((↑) : X → OnePoint X) ⁻¹' V ∈ 𝓝 x :=
          OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hzV)
        obtain ⟨U, hU_B, hxU, hUV⟩ := hB_basis.mem_nhds_iff.mp hxV
        refine ⟨((↑) : X → OnePoint X) '' U, Or.inl ⟨U, hU_B, rfl⟩, ⟨x, hxU, rfl⟩, ?_⟩
        rintro _ ⟨y, hyU, rfl⟩
        exact hUV hyU
    have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ :=
      TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hℬ_open hℬ_nhds
    have : SecondCountableTopology (OnePoint X) :=
      hℬ_basis.secondCountableTopology hℬ_count
    have : TopologicalSpace.MetrizableSpace (OnePoint X) :=
      TopologicalSpace.metrizableSpace_of_t3_secondCountable (OnePoint X)
    let := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
    have : PolishSpace (OnePoint X) := inferInstance
    exact OnePoint.isOpenEmbedding_coe.polishSpace
  have hemb := kernelMeanEmbedding_prob_isEmbedding_lch hk₁_psd hk₁_cont hk₁_bd hk₁_ispd hc₀
  let e : ProbabilityMeasure X ≃ₜ
      {μ : ProbabilityMeasure X // (μ : Measure X).InnerRegularCompactLTTop} :=
    { toFun := fun μ ↦ ⟨μ, inferInstance⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  have hemb' : Topology.IsEmbedding
      (fun μ : ProbabilityMeasure X ↦ hk₁_psd.kernelMeanEmbedding (μ : Measure X)) :=
    hemb.comp e.isEmbedding
  have hfun :
      (fun μ ν : ProbabilityMeasure X ↦
          deepMeasureKernel k₁ φ μ.toFiniteMeasure ν.toFiniteMeasure) =
        fun μ ν : ProbabilityMeasure X ↦
          φ (‖hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
              hk₁_psd.kernelMeanEmbedding (ν : Measure X)‖ ^ 2) :=
    funext fun μ ↦ funext fun ν ↦
      deepMeasureKernel_eq_norm_sq hk₁_psd hk₁_cont hk₁_bd φ μ.toFiniteMeasure ν.toFiniteMeasure
  rw [hfun]
  exact polishHilbertMapKernel_of_continuous hemb'.continuous hemb'.injective hφ

/-- **Theorem 5.1, Part 1** (`\label{thm:deepkernelM1}`, general Polish case):
For any Polish space $\mathcal{X}$, continuous bounded kernel $k_1$ integrally strictly
positive definite on $\mathcal{M}(\mathcal{X})$, and $\varphi \in \Phi_\infty^+$, the deep kernel
$k_2$ is integrally strictly positive definite with respect to
$\mathcal{M}(\mathcal{M}_1(\mathcal{X}))$. -/
theorem deepMeasureKernel_isIntegrallyStrictlyPosDef_prob_of_polish
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    (hk₁_ispd : IsIntegrallyStrictlyPosDef k₁ Set.univ)
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun μ ν : ProbabilityMeasure X ↦ deepMeasureKernel k₁ φ μ.toFiniteMeasure ν.toFiniteMeasure)
      Set.univ := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have : SecondCountableTopology X := PolishSpace.toSecondCountableTopology
  have : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : TopologicalSpace.SeparableSpace hk₁_psd.KolmogorovSpace :=
    separableSpace_kolmogorovSpace_of_cont hk₁_psd hk₁_cont
  have hfun :
      (fun μ ν : ProbabilityMeasure X ↦
          deepMeasureKernel k₁ φ μ.toFiniteMeasure ν.toFiniteMeasure) =
        fun μ ν : ProbabilityMeasure X ↦
          φ (‖hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
              hk₁_psd.kernelMeanEmbedding (ν : Measure X)‖ ^ 2) :=
    funext fun μ ↦ funext fun ν ↦
      deepMeasureKernel_eq_norm_sq hk₁_psd hk₁_cont hk₁_bd φ μ.toFiniteMeasure ν.toFiniteMeasure
  rw [hfun]
  exact polishHilbertMapKernel_of_continuous
    (continuous_kernelMeanEmbedding_prob hk₁_psd hk₁_cont hk₁_bd)
    (kernelMeanEmbedding_prob_injective hk₁_psd hk₁_cont hk₁_bd hk₁_ispd) hφ

/-- **Theorem 5.1, Part 2**:
Let $\mathcal{X}$ be a Polish space, $k_1$ a continuous bounded kernel integrally strictly
positive definite with respect to $\mathcal{M}(\mathcal{X})$, and $\varphi \in \Phi_\infty^+$.
Then the deep kernel $k_2$ is integrally strictly positive definite with respect to
$\mathcal{M}(\mathcal{M}_+(\mathcal{X}))$. -/
theorem deepMeasureKernel_isIntegrallyStrictlyPosDef_finite
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    (hk₁_ispd : IsIntegrallyStrictlyPosDef k₁ Set.univ)
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef (deepMeasureKernel k₁ φ) Set.univ := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have : SecondCountableTopology X := PolishSpace.toSecondCountableTopology
  have : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : TopologicalSpace.SeparableSpace hk₁_psd.KolmogorovSpace :=
    separableSpace_kolmogorovSpace_of_cont hk₁_psd hk₁_cont
  have hfun : deepMeasureKernel k₁ φ =
      fun μ ν : FiniteMeasure X ↦
        φ (‖hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
            hk₁_psd.kernelMeanEmbedding (ν : Measure X)‖ ^ 2) :=
    funext fun μ ↦ funext fun ν ↦
      deepMeasureKernel_eq_norm_sq hk₁_psd hk₁_cont hk₁_bd φ μ ν
  rw [hfun]
  exact polishHilbertMapKernel_of_continuous
    (continuous_kernelMeanEmbedding_finite hk₁_psd hk₁_cont hk₁_bd)
    (kernelMeanEmbedding_finite_injective hk₁_psd hk₁_cont hk₁_bd hk₁_ispd) hφ

end DeepKernels

/-! ### Proposition 5.3: Fourier $L^2(\lambda)$-kernels on $\mathcal{M}_1(\mathbb{R}^d)$ -/

section FourierKernel

/-- Embedding $\Phi : \mathcal{M}_1(\mathbb{R}^d) \to L^2(\lambda; \mathbb{C})$ sending each
probability measure $\mu$ to its characteristic function
$\hat{\mu}(s) = \int e^{i\langle x, s\rangle}\,d\mu(x)$. -/
noncomputable def fourierL2Embed {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam]
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Lp ℂ 2 lam :=
  have : IsProbabilityMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
  (MemLp.of_bound
    (continuous_charFun (μ := (μ : Measure (EuclideanSpace ℝ (Fin d))))).aestronglyMeasurable 1
    (ae_of_all _ fun s ↦
      norm_charFun_le_one (μ := (μ : Measure (EuclideanSpace ℝ (Fin d)))) s)).toLp
    (charFun (μ : Measure (EuclideanSpace ℝ (Fin d))))

/-- Fourier $L^2(\lambda)$-kernel
$k(\mu, \nu) := \varphi(\|\hat{\mu} - \hat{\nu}\|_{L^2(\lambda)}^2)$ on
$\mathcal{M}_1(\mathbb{R}^d)$. -/
noncomputable def fourierL2Kernel {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam]
    (φ : ℝ → ℝ) (μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  φ (‖fourierL2Embed lam μ - fourierL2Embed lam ν‖ ^ 2)

private lemma fourierL2Embed_coeFn {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam]
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    (fourierL2Embed lam μ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[lam]
      charFun (μ : Measure (EuclideanSpace ℝ (Fin d))) := by
  unfold fourierL2Embed
  exact MemLp.coeFn_toLp _

private lemma fourierL2Embed_injective {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure] :
    Function.Injective (fourierL2Embed lam) := by
  intro μ ν h_eq
  have : IsProbabilityMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
  have : IsProbabilityMeasure (ν : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
  have : IsFiniteMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
  have : IsFiniteMeasure (ν : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
  have hae : charFun (μ : Measure _) =ᵐ[lam] charFun (ν : Measure _) := by
    have hμ := fourierL2Embed_coeFn lam μ
    have hν := fourierL2Embed_coeFn lam ν
    filter_upwards [hμ, hν] with s hsμ hsν
    rw [← hsμ, h_eq, hsν]
  have hcf : charFun (μ : Measure _) = charFun (ν : Measure _) :=
    (Continuous.ae_eq_iff_eq lam continuous_charFun continuous_charFun).mp hae
  exact Subtype.ext
    (Measure.ext_of_charFun
      (μ := (μ : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (ν : Measure (EuclideanSpace ℝ (Fin d)))) hcf)

private lemma fourierL2Embed_continuous {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam] :
    Continuous (fourierL2Embed lam) := by
  refine continuous_iff_seqContinuous.mpr fun μs μ₀ hlim ↦ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcf_lim : ∀ s : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ charFun (μs n : Measure _) s) atTop (𝓝 (charFun (μ₀ : Measure _) s)) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlim
  have h_sq_lim : Tendsto
      (fun n ↦ ∫ s : EuclideanSpace ℝ (Fin d),
        ‖charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s‖ ^ 2 ∂lam)
      atTop (𝓝 0) := by
    have h0 : (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂lam) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
      (fun n ↦ ((continuous_charFun.sub continuous_charFun).norm.pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun s ↦ ?_)
      (ae_of_all _ fun s ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s‖ ≤ 2 := by
        calc ‖charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s‖
          _ ≤ ‖charFun (μs n : Measure _) s‖ + ‖charFun (μ₀ : Measure _) s‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one s) (norm_charFun_le_one s)
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s)]
    · have hsub := (hcf_lim s).sub_const (charFun (μ₀ : Measure _) s)
      rw [sub_self] at hsub
      simpa using hsub.norm.pow 2
  filter_upwards [Metric.tendsto_nhds.mp h_sq_lim (ε ^ 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn
  rw [dist_eq_norm]
  have hnorm_sq : ‖fourierL2Embed lam (μs n) - fourierL2Embed lam μ₀‖ ^ 2 =
      ∫ s : EuclideanSpace ℝ (Fin d),
        ‖charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s‖ ^ 2 ∂lam := by
    let df := fourierL2Embed lam (μs n) - fourierL2Embed lam μ₀
    have hdiff_coe : (df : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[lam]
        fun s ↦ charFun (μs n : Measure _) s - charFun (μ₀ : Measure _) s := by
      have h1 := Lp.coeFn_sub (fourierL2Embed lam (μs n)) (fourierL2Embed lam μ₀)
      have h2 := fourierL2Embed_coeFn lam (μs n)
      have h3 := fourierL2Embed_coeFn lam μ₀
      filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
      rw [hs1, Pi.sub_apply, hs2, hs3]
    have h_inner_c : (inner (𝕜 := ℂ) df df : ℂ) = (‖df‖ : ℂ) ^ 2 :=
      inner_self_eq_norm_sq_to_K df
    have h_inner : ‖df‖ ^ 2 = (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam).re := by
      have hre := congr_arg Complex.re h_inner_c
      simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
      rw [← hre, L2.inner_def]
    have h_comm : Complex.reCLM (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam) =
        ∫ s, Complex.reCLM (inner (𝕜 := ℂ) (df s) (df s)) ∂lam :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner df df)).symm
    rw [h_inner]
    change Complex.reCLM (∫ s, inner (𝕜 := ℂ) (df s) (df s) ∂lam) = _
    rw [h_comm]
    refine integral_congr_ae (hdiff_coe.mono fun s hs ↦ ?_)
    change (inner (𝕜 := ℂ) (df s) (df s)).re = _
    rw [hs]
    simp [sq]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hnorm_sq.trans_lt hn)

private lemma separableSpace_lp_real_two {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (lam : Measure X) [IsFiniteMeasure lam] [lam.IsOpenPosMeasure] :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 lam) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : MeasureTheory.IsBorelRegularMetricMeasure lam :=
    MeasureTheory.isBorelRegularMetricMeasure_of_borelSpace lam fun x _ _ ↦ measure_lt_top lam _
  exact MeasureTheory.separableSpace_lp_of_isBorelRegular_of_secondCountable (by norm_num)

private lemma separableSpace_lp_complex_two {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (lam : Measure X) [IsFiniteMeasure lam] [lam.IsOpenPosMeasure] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 lam) := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 lam) := separableSpace_lp_real_two lam
  let combine : Lp ℝ 2 lam × Lp ℝ 2 lam → Lp ℂ 2 lam :=
    fun p ↦ Complex.ofRealCLM.compLp p.1 + Complex.I • Complex.ofRealCLM.compLp p.2
  have hcont : Continuous combine :=
    ((Complex.ofRealCLM.compLpL 2 lam).continuous.comp continuous_fst).add
      (((Complex.ofRealCLM.compLpL 2 lam).continuous.comp continuous_snd).const_smul Complex.I)
  have hsurj : Function.Surjective combine := by
    intro f
    refine ⟨(Complex.reCLM.compLp f, Complex.imCLM.compLp f), ?_⟩
    ext1
    have h1 := Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp f))
      (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp f))
    have h2 := Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp f))
    have h3 := ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM (Complex.reCLM.compLp f)
    have h4 := ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM (Complex.imCLM.compLp f)
    have h5 := ContinuousLinearMap.coeFn_compLp Complex.reCLM f
    have h6 := ContinuousLinearMap.coeFn_compLp Complex.imCLM f
    filter_upwards [h1, h2, h3, h4, h5, h6] with s hs1 hs2 hs3 hs4 hs5 hs6
    dsimp only [combine]
    rw [hs1, Pi.add_apply, hs2, Pi.smul_apply, hs3, hs4, hs5, hs6]
    simp [mul_comm Complex.I]
  exact hsurj.denseRange.separableSpace hcont

/-- **Proposition 5.3**: Let $\lambda$ be a probability measure on
$\mathbb{R}^d$ with full support, and let $\varphi \in \Phi_\infty^+$. Then
$k(\mu, \nu) := \varphi(\|\hat{\mu} - \hat{\nu}\|_{L^2(\lambda)}^2)$ is integrally strictly
positive definite with respect to $\mathcal{M}(\mathcal{M}_1(\mathbb{R}^d))$, where
$\mathcal{M}_1(\mathbb{R}^d)$ carries the topology of weak convergence. -/
theorem fourierL2Kernel_isIntegrallyStrictlyPosDef {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure]
    [PolishSpace (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))]
    [BorelSpace (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))]
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef (fourierL2Kernel lam φ) Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 lam) := separableSpace_lp_complex_two lam
  let _ : InnerProductSpace ℝ (Lp ℂ 2 lam) := InnerProductSpace.complexToReal
  exact polishHilbertMapKernel_of_continuous
    (fourierL2Embed_continuous lam) (fourierL2Embed_injective lam) hφ

end FourierKernel

/-! ### Examples 5.1–5.3: Wasserstein Monge embedding, translation-invariant, and radial kernels -/

section Examples

/-- **Example 5.1** (Integrally strictly positive definite kernels on $2$-Wasserstein space via
the Monge embedding of Mérigot, Delalande, and Chazal 2020, Theorem 3.1): Let $K$ be a nonempty
compact metric Borel space (such as a nonempty compact subset of $\mathbb{R}^d$), and let
$T : \mathcal{P}_2(K) \to H$ be a Monge embedding into a separable real Hilbert space $H$ (such
as $L^2(K', \mathbb{R}^d)$) satisfying the bi-Hölder equivalence
$W_2(\mu, \nu) \le \|T_\mu - T_\nu\|_H \le C W_2(\mu, \nu)^{2/15}$. Then for any
$\varphi \in \Phi_\infty^+$, $k(\mu, \nu) := \varphi(\|T_\mu - T_\nu\|_H^2)$ is integrally
strictly positive definite with respect to $\mathcal{M}(\mathcal{P}_2(K))$. -/
theorem mongeWassersteinKernel_isIntegrallyStrictlyPosDef
    {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {T : TauCeti.WassersteinSpace 2 K → H}
    (h_lower : ∀ μ ν : TauCeti.WassersteinSpace 2 K, dist μ ν ≤ ‖T μ - T ν‖)
    {C : ℝ} (hC : 0 ≤ C)
    (h_upper : ∀ μ ν : TauCeti.WassersteinSpace 2 K,
      ‖T μ - T ν‖ ≤ C * dist μ ν ^ ((2 : ℝ) / 15))
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun μ ν : TauCeti.WassersteinSpace 2 K ↦ φ (‖T μ - T ν‖ ^ 2)) Set.univ := by
  have : PolishSpace (TauCeti.WassersteinSpace 2 K) :=
    MeasureTheory.polishSpace_wassersteinSpace_two
  have : BorelSpace (TauCeti.WassersteinSpace 2 K) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  have hT_inj : Function.Injective T := by
    intro μ ν h_eq
    have hd : dist μ ν ≤ 0 := by
      have h1 := h_lower μ ν
      rw [h_eq, sub_self, norm_zero] at h1
      exact h1
    exact dist_le_zero.mp hd
  have hT_cont : Continuous T := by
    rw [continuous_iff_continuousAt]
    intro μ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ : ℝ := (ε / (C + 1)) ^ ((15 : ℝ) / 2)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨δ, hδ_pos, fun {μ} hμ ↦ ?_⟩
    rw [dist_eq_norm]
    have h_rpow : dist μ μ₀ ^ ((2 : ℝ) / 15) ≤ ε / (C + 1) := by
      calc dist μ μ₀ ^ ((2 : ℝ) / 15)
        _ ≤ δ ^ ((2 : ℝ) / 15) :=
          Real.rpow_le_rpow dist_nonneg hμ.le (by norm_num)
        _ = ε / (C + 1) := by
          dsimp only [δ]
          rw [← Real.rpow_mul (by positivity)]
          norm_num
    calc ‖T μ - T μ₀‖
      _ ≤ C * dist μ μ₀ ^ ((2 : ℝ) / 15) := h_upper μ μ₀
      _ ≤ C * (ε / (C + 1)) := by gcongr
      _ < (C + 1) * (ε / (C + 1)) := by
        have hpos : 0 < ε / (C + 1) := by positivity
        nlinarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact polishHilbertMapKernel_of_continuous hT_cont hT_inj hφ

/-- The set $\mathcal{F}_d \subseteq L^2(\lambda; \mathbb{C})$ of characteristic functions of
probability measures on $\mathbb{R}^d$ (Bochner spectral representations of normalized continuous
translation-invariant positive definite kernels). -/
noncomputable def CharacteristicFunctionSet {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam] :
    Set (Lp ℂ 2 lam) :=
  Set.range (fourierL2Embed lam)

/-- **Example 5.2 (Part 1)**: When $\mathcal{F}_d$ is closed in
$L^2(\lambda; \mathbb{C})$ (for instance, when $\lambda$ has a strictly positive Lebesgue density
such as a non-degenerate Gaussian), the restriction of $\tilde{k}(f, g) =
\varphi(\|f - g\|_{L^2(\lambda)}^2)$ to $\mathcal{F}_d$ is integrally strictly positive definite
with respect to $\mathcal{M}(\mathcal{F}_d)$ equipped with the $L^2(\lambda)$-norm topology. -/
theorem translationInvariantKernel_isIntegrallyStrictlyPosDef_of_isClosed {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure]
    [MeasurableSpace (CharacteristicFunctionSet lam)]
    [BorelSpace (CharacteristicFunctionSet lam)]
    (hclosed : IsClosed (CharacteristicFunctionSet lam))
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : CharacteristicFunctionSet lam ↦ φ (‖(f : Lp ℂ 2 lam) - (g : Lp ℂ 2 lam)‖ ^ 2))
      Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 lam) := separableSpace_lp_complex_two lam
  let _ : InnerProductSpace ℝ (Lp ℂ 2 lam) := InnerProductSpace.complexToReal
  have : SecondCountableTopology (Lp ℂ 2 lam) :=
    UniformSpace.secondCountable_of_separable _
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Lp ℂ 2 lam) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  have : PolishSpace (Lp ℂ 2 lam) := ⟨⟩
  have : PolishSpace (CharacteristicFunctionSet lam) := hclosed.polishSpace
  exact polishHilbertMapKernel_of_continuous continuous_subtype_val Subtype.val_injective hφ

/-- **Example 5.2 (Part 2)**: For any Polish topology on $\mathcal{F}_d$
making the inclusion $\mathcal{F}_d \hookrightarrow L^2(\lambda; \mathbb{C})$ continuous (in
particular, the topology of pointwise or compact convergence on $\mathbb{R}^d$, which by Lévy's
continuity theorem is homeomorphic to $\mathcal{M}_1(\mathbb{R}^d)$ for every full-support
probability measure $\lambda$), the restriction of $\tilde{k}(f, g) =
\varphi(\|f - g\|_{L^2(\lambda)}^2)$ to $\mathcal{F}_d$ is integrally strictly positive definite
with respect to $\mathcal{M}(\mathcal{F}_d)$. -/
theorem translationInvariantKernel_isIntegrallyStrictlyPosDef {d : ℕ}
    (lam : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure]
    [TopologicalSpace (CharacteristicFunctionSet lam)]
    [PolishSpace (CharacteristicFunctionSet lam)]
    [MeasurableSpace (CharacteristicFunctionSet lam)]
    [BorelSpace (CharacteristicFunctionSet lam)]
    (h_cont : Continuous (Subtype.val : CharacteristicFunctionSet lam → Lp ℂ 2 lam))
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : CharacteristicFunctionSet lam ↦ φ (‖(f : Lp ℂ 2 lam) - (g : Lp ℂ 2 lam)‖ ^ 2))
      Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 lam) := separableSpace_lp_complex_two lam
  let _ : InnerProductSpace ℝ (Lp ℂ 2 lam) := InnerProductSpace.complexToReal
  exact polishHilbertMapKernel_of_continuous h_cont Subtype.val_injective hφ

/-- Embedding sending each finite Borel measure $\nu$ on $[0, \infty)$ to its Laplace transform
$t \mapsto \int_{[0, \infty)} e^{-x t}\,d\nu(x)$ in $L^2(\lambda; \mathbb{R})$ (Example 5.3). -/
noncomputable def laplaceL2Embed
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam]
    (ν : FiniteMeasure ℝ≥0) : Lp ℝ 2 lam :=
  have : IsFiniteMeasure (ν : Measure ℝ≥0) := inferInstance
  (MemLp.of_bound
    (by
      have hprof : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
        ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have hcont : Continuous (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ)) :=
        hprof.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.coe_nonneg
      exact hcont.aestronglyMeasurable)
    ((ν : Measure ℝ≥0).real Set.univ)
    (ae_of_all _ fun t ↦ by
      have hprof : IsLaplaceKernelProfile (TauCeti.laplaceTransform (ν : Measure ℝ≥0)) :=
        ⟨(ν : Measure ℝ≥0), inferInstance, fun _ _ ↦ rfl⟩
      have h := hprof.nonneg_and_le_zero t.coe_nonneg
      rw [Real.norm_of_nonneg h.1]
      exact h.2.trans_eq (TauCeti.laplaceTransform_zero _))).toLp
    (fun t : ℝ≥0 ↦ TauCeti.laplaceTransform (ν : Measure ℝ≥0) (t : ℝ))

/-- The set $\Phi_\infty \subseteq L^2(\lambda; \mathbb{R})$ of Laplace transforms of finite
Borel measures on $[0, \infty)$ (Example 5.3). -/
noncomputable def LaplaceKernelProfileSet
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] : Set (Lp ℝ 2 lam) :=
  Set.range (laplaceL2Embed lam)

/-- **Example 5.3 (Part 1)**: When $\Phi_\infty$ is closed in $L^2(\lambda; \mathbb{R})$ for a
full-support probability measure $\lambda$ on $[0, \infty)$, the kernel
$k(f, g) := \varphi(\|f - g\|_{L^2(\lambda)}^2)$ is integrally strictly positive definite with
respect to $\mathcal{M}(\Phi_\infty)$. -/
theorem radialKernelProfileSet_isIntegrallyStrictlyPosDef_of_isClosed
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure]
    [MeasurableSpace (LaplaceKernelProfileSet lam)]
    [BorelSpace (LaplaceKernelProfileSet lam)]
    (hclosed : IsClosed (LaplaceKernelProfileSet lam))
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : LaplaceKernelProfileSet lam ↦ φ (‖(f : Lp ℝ 2 lam) - (g : Lp ℝ 2 lam)‖ ^ 2))
      Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 lam) := separableSpace_lp_real_two lam
  have : SecondCountableTopology (Lp ℝ 2 lam) :=
    UniformSpace.secondCountable_of_separable _
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Lp ℝ 2 lam) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  have : PolishSpace (Lp ℝ 2 lam) := ⟨⟩
  have : PolishSpace (LaplaceKernelProfileSet lam) := hclosed.polishSpace
  exact polishHilbertMapKernel_of_continuous continuous_subtype_val Subtype.val_injective hφ

/-- **Example 5.3 (Part 2)**: For any Polish topology on $\Phi_\infty$ making the inclusion
$\Phi_\infty \hookrightarrow L^2(\lambda; \mathbb{R})$ continuous (such as the topology of
pointwise or compact convergence on $[0, \infty)$), the kernel
$k(f, g) := \varphi(\|f - g\|_{L^2(\lambda)}^2)$ is integrally strictly positive definite with
respect to $\mathcal{M}(\Phi_\infty)$. -/
theorem radialKernelProfileSet_isIntegrallyStrictlyPosDef
    (lam : Measure ℝ≥0) [IsProbabilityMeasure lam] [lam.IsOpenPosMeasure]
    [TopologicalSpace (LaplaceKernelProfileSet lam)]
    [PolishSpace (LaplaceKernelProfileSet lam)]
    [MeasurableSpace (LaplaceKernelProfileSet lam)]
    [BorelSpace (LaplaceKernelProfileSet lam)]
    (h_cont : Continuous (Subtype.val : LaplaceKernelProfileSet lam → Lp ℝ 2 lam))
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : LaplaceKernelProfileSet lam ↦ φ (‖(f : Lp ℝ 2 lam) - (g : Lp ℝ 2 lam)‖ ^ 2))
      Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 lam) := separableSpace_lp_real_two lam
  exact polishHilbertMapKernel_of_continuous h_cont Subtype.val_injective hφ

/-- **Example 5.3** (General closed subsets of $L^2(\lambda; \mathbb{R})$): Let $\lambda$ be a
finite Borel measure on $\mathbb{R}$ with full support, let $\mathcal{L} \subseteq L^2(\lambda;
\mathbb{R})$ be closed, and let $\varphi \in \Phi_\infty^+$. Then
$k(f, g) := \varphi(\|f - g\|_{L^2(\lambda)}^2)$ is integrally strictly positive definite with
respect to $\mathcal{M}(\mathcal{L})$. -/
theorem radialKernelSpace_isIntegrallyStrictlyPosDef
    (lam : Measure ℝ) [IsFiniteMeasure lam] [lam.IsOpenPosMeasure]
    (L : Set (Lp ℝ 2 lam))
    [MeasurableSpace L] [BorelSpace L]
    (hL_closed : IsClosed L)
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef
      (fun f g : L ↦ φ (‖(f : Lp ℝ 2 lam) - (g : Lp ℝ 2 lam)‖ ^ 2)) Set.univ := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 lam) := separableSpace_lp_real_two lam
  have : SecondCountableTopology (Lp ℝ 2 lam) :=
    UniformSpace.secondCountable_of_separable _
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Lp ℝ 2 lam) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  have : PolishSpace (Lp ℝ 2 lam) := ⟨⟩
  have : PolishSpace L := hL_closed.polishSpace
  exact polishHilbertMapKernel_of_continuous continuous_subtype_val Subtype.val_injective hφ

end Examples

end Papers.arxiv_2206_07588

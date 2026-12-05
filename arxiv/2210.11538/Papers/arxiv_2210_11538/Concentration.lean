module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, and Arya
   Mazumdar, "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.TrimmedMean
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Two-Level Sub-Gaussian Gradient Concentration and Iterate Deviations

Volumetric `δ`-net discretization, Carathéodory measurability for projected gradient iterates,
and two-level Hoeffding concentration bounds for client and cluster-level empirical gradients under
`IsRegularSampleLoss` ("An Improved Algorithm for Clustered Federated Learning",
`arXiv:2210.11538v1`, Appendix C.2 and Appendix D.6–D.7):

1. **Product sample spaces & covering nets**: `clientMeasure`, `globalMeasure`, `localEmpGrad`,
   and volumetric `δ`-nets `exists_finset_isCover_of_isBoundedClosedConvex` on bounded closed
   convex domains `𝒲 ⊆ ℝ^d`.
2. **Coordinate-wise sub-Gaussian Hoeffding tails**:
   - Single-client gradient concentration `measureReal_localEmpGrad_coord_sub_ge_le`.
   - Two-level cluster good-subset mean gradient concentration
     `measureReal_subset_mean_coord_sub_ge_le`.
3. **Uniform-over-`𝒲` gradient concentration (`lem:trmean` assumptions made explicit)**:
   - Explicit net failure events `nodeNetBadEvent` and `clusterNetBadEvent`, their null
     measurability, and volumetric union bounds `measureReal_nodeNetBadEvent_le` and
     `measureReal_clusterNetBadEvent_le`.
   - Uniform gradient deviation bounds outside the net events, explicit in intra-cluster
     gradient heterogeneity `H_grad` and trimming/impurity parameters `≤ β < 1/2`.
4. **Iterate deviation bounds (`lem:conv_node_int` and cluster iterates)**:
   - `norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent` (`lem:conv_node_int`),
   - `norm_trimmedMeanGD_sub_clusterMinimizer_le`.
5. **Carathéodory measurability**: `aemeasurable_localTrainGD_of_isRegularSampleLoss` showing
   that `T`-step local projected gradient iterates are `AEMeasurable` on `globalMeasure 𝒟 n`
   whenever each sample loss `f w` is `AEStronglyMeasurable`.

## Main declarations

* `Papers.arxiv_2210_11538.clientMeasure`,
  `Papers.arxiv_2210_11538.globalMeasure`,
  `Papers.arxiv_2210_11538.localEmpGrad`.
* `Papers.arxiv_2210_11538.exists_finset_isCover_of_isBoundedClosedConvex`.
* `Papers.arxiv_2210_11538.nodeNetBadEvent`,
  `Papers.arxiv_2210_11538.clusterNetBadEvent`,
  `Papers.arxiv_2210_11538.measureReal_nodeNetBadEvent_le`,
  `Papers.arxiv_2210_11538.measureReal_clusterNetBadEvent_le`.
* `Papers.arxiv_2210_11538.norm_localEmpGrad_sub_popGrad_lt_of_notMem_nodeNetBadEvent`,
  `Papers.arxiv_2210_11538.norm_trimmedMean_empGrad_sub_clusterPopGrad_le`,
  `Papers.arxiv_2210_11538.norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent`,
  `Papers.arxiv_2210_11538.norm_trimmedMeanGD_sub_clusterMinimizer_le`.
* `Papers.arxiv_2210_11538.aemeasurable_localTrainGD_of_isRegularSampleLoss`.

## Source correspondence

* `proof.tex`: Appendix C.2,
  and general volumetric/deterministic core of Appendix D.6–D.7.

## Formalization Notes

* Lemma `\label{lem:trmean}` (`proof.tex`, Appendix D.7) and Lemma `\label{lem:cluster_conv}`
  (`proof.tex`, Appendix D.6) omit the intra-cluster gradient heterogeneity error `H_grad`
  arising when `popGrad gradF 𝒟 i w` differs from `clusterPopGrad gradF 𝒟 CStar c' w` across
  clients `i` in the same cluster (present even at `ε₁ = 0`, `α = 0`, and `n → ∞`), and omit
  the cluster impurity-level hypothesis `≤ α ≤ β < 1/2`; see `Papers/arxiv_2210_11538/README.md`
  and `Papers/arxiv_2210_11538/ErrataConvergence.lean`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Product Probability Spaces and Covering Nets -/

section ProductSpacesAndNets

/-- Product probability measure `𝒟_i^{⊗ n_i}` on client `i`'s local sample tuple
`Fin (n i) → 𝒵`. -/
def clientMeasure {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ) (i : Fin m) : Measure (Fin (n i) → 𝒵) :=
  Measure.pi fun _ : Fin (n i) ↦ 𝒟 i

/-- Definitional unfolding of `clientMeasure`. -/
theorem clientMeasure_def {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ) (i : Fin m) :
    clientMeasure 𝒟 n i = Measure.pi fun _ : Fin (n i) ↦ 𝒟 i := rfl

instance instIsProbabilityMeasureClientMeasure {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)] (n : Fin m → ℕ) (i : Fin m) :
    IsProbabilityMeasure (clientMeasure 𝒟 n i) := by
  rw [clientMeasure_def]
  infer_instance

/-- Joint product probability measure `⨂_{i ∈ [m]} 𝒟_i^{⊗ n_i}` on the full federated sample
tuple `(i : Fin m) → Fin (n i) → 𝒵`. -/
def globalMeasure {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ) : Measure ((i : Fin m) → Fin (n i) → 𝒵) :=
  Measure.pi fun i : Fin m ↦ clientMeasure 𝒟 n i

/-- Definitional unfolding of `globalMeasure`. -/
theorem globalMeasure_def {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ) :
    globalMeasure 𝒟 n = Measure.pi fun i : Fin m ↦ clientMeasure 𝒟 n i := rfl

instance instIsProbabilityMeasureGlobalMeasure {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)] (n : Fin m → ℕ) :
    IsProbabilityMeasure (globalMeasure 𝒟 n) := by
  rw [globalMeasure_def]
  infer_instance

/-- Client-local empirical gradient `(1 / n_i) ∑_{j=1}^{n_i} ∇_w f(w, z_j)` viewed directly on
a single client's sample tuple `samp_i : Fin n_i → 𝒵`. -/
def localEmpGrad {d : ℕ} {𝒵 : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n_i : ℕ) (samp_i : Fin n_i → 𝒵) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (n_i : ℝ)) • ∑ j : Fin n_i, gradF w (samp_i j)

/-- Definitional unfolding of `localEmpGrad`. -/
theorem localEmpGrad_def {d : ℕ} {𝒵 : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n_i : ℕ) (samp_i : Fin n_i → 𝒵) (w : EuclideanSpace ℝ (Fin d)) :
    localEmpGrad gradF n_i samp_i w = (1 / (n_i : ℝ)) • ∑ j : Fin n_i, gradF w (samp_i j) :=
  rfl

@[simp, grind =]
theorem empGrad_eq_localEmpGrad {d m : ℕ} {𝒵 : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin d)) :
    empGrad gradF n samp i w = localEmpGrad gradF (n i) (samp i) w := rfl

/-- Average population gradient `∇ℱ_c(w) = (1 / |G_c|) ∑_{i ∈ G_c} ∇F_i(w)` for cluster `c`. -/
def clusterPopGrad {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (CStar : Fin m → Fin C) (c : Fin C)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  subsetPopGrad gradF 𝒟 (clusterNodes CStar c) w

/-- Definitional unfolding of `clusterPopGrad`. -/
theorem clusterPopGrad_def {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (CStar : Fin m → Fin C) (c : Fin C)
    (w : EuclideanSpace ℝ (Fin d)) :
    clusterPopGrad gradF 𝒟 CStar c w = subsetPopGrad gradF 𝒟 (clusterNodes CStar c) w := rfl

/-- `clusterPopLoss` is `L`-smooth with gradient `clusterPopGrad`. -/
theorem hasLipschitzGrad_clusterPopLoss {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (CStar : Fin m → Fin C) (c : Fin C) :
    TauCeti.HasLipschitzGrad L (clusterPopLoss f 𝒟 CStar c) (clusterPopGrad gradF 𝒟 CStar c) := by
  have hsub := hasLipschitzGrad_subsetPopLoss hreg 𝒟 hf_meas hf_int (clusterNodes CStar c)
  rw [show clusterPopLoss f 𝒟 CStar c = subsetPopLoss f 𝒟 (clusterNodes CStar c) from
      funext fun _ ↦ clusterPopLoss_def _ _ _ _ _,
    show clusterPopGrad gradF 𝒟 CStar c = subsetPopGrad gradF 𝒟 (clusterNodes CStar c) from
      funext fun _ ↦ clusterPopGrad_def _ _ _ _ _]
  exact hsub

/-- Volumetric internal `δ`-net for any nonempty bounded closed convex set `𝒲 ⊆ ℝ^d`:
produces `N : Finset (EuclideanSpace ℝ (Fin d))` with `(N : Set _) ⊆ 𝒲`, `N.Nonempty`,
`Metric.IsCover ⟨δ, hδ.le⟩ 𝒲 N`, and `N.card ≤ (1 + 2 * D / δ) ^ d`. -/
theorem exists_finset_isCover_of_isBoundedClosedConvex {d : ℕ}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D δ : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hδ : 0 < δ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ 𝒲 ∧
      N.Nonempty ∧
      (∀ w ∈ 𝒲, ∃ v ∈ N, ‖w - v‖ ≤ δ) ∧
      (N.card : ℝ) ≤ (1 + 2 * D / δ) ^ d := by
  obtain ⟨x₀, hx₀⟩ := h𝒲.1
  have hsub : 𝒲 ⊆ Metric.closedBall x₀ D := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h𝒲.2.2.2.2 x hx x₀ hx₀
  let rNN : ℝ≥0 := ⟨D, h𝒲.2.2.2.1⟩
  let δNN : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδNN : δNN ≠ 0 := by
    intro h
    have : δ = 0 := congrArg NNReal.toReal h
    exact hδ.ne' this
  obtain ⟨N, hNW, hNcov, hNcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := EuclideanSpace ℝ (Fin d)) (A := 𝒲) (x := x₀) (r := rNN) hδNN hsub
  have hNne : N.Nonempty := by
    have hcov_ne : (N : Set (EuclideanSpace ℝ (Fin d))).Nonempty := hNcov.nonempty h𝒲.1
    exact Finset.coe_nonempty.mp hcov_ne
  refine ⟨N, hNW, hNne, fun w hw ↦ ?_, ?_⟩
  · have hmem : w ∈ ⋃ y ∈ (N : Set (EuclideanSpace ℝ (Fin d))), Metric.closedBall y δ :=
      Metric.isCover_iff_subset_iUnion_closedBall.mp hNcov hw
    simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall, exists_prop] at hmem
    obtain ⟨v, hvN, hdist⟩ := hmem
    exact ⟨v, hvN, by rwa [← dist_eq_norm]⟩
  · rw [finrank_euclideanSpace_fin] at hNcard
    exact hNcard

end ProductSpacesAndNets

/-! ### 2. Coordinate-Wise Sub-Gaussian Hoeffding Tail Bounds -/

section SubgaussianHoeffding

private lemma nonempty_of_isProbabilityMeasure {𝒵 : Type*} [MeasurableSpace 𝒵]
    (μ : Measure 𝒵) [IsProbabilityMeasure μ] : Nonempty 𝒵 := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu := IsProbabilityMeasure.measure_univ (μ := μ)
  have hbot : (Set.univ : Set 𝒵) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z _ ↦ isEmptyElim z
  rw [hbot, measure_empty] at hu
  exact zero_ne_one hu

private lemma hasSubgaussianMGF_mono_param {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (h : HasSubgaussianMGF X c₁ μ) (hle : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans <| Real.exp_le_exp.mpr <| by
    have hc : (c₁ : ℝ) ≤ (c₂ : ℝ) := mod_cast hle
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg t)) zero_le_two

private lemma aemeasurable_coord_gradF {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m)
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    AEMeasurable (fun z ↦ coord (gradF w z) k) (𝒟 i) := by
  have hg := aestronglyMeasurable_grad_of_hasFDerivAt hf_meas
    (fun u z ↦ (hreg.2.2.2.2 z).2.1 u) w
  exact (EuclideanSpace.proj k).continuous.measurable.comp_aemeasurable hg.aemeasurable

private lemma integral_coord_gradF_eq {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} (h𝒲 : 𝒲.Nonempty)
    {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) [IsFiniteMeasure (𝒟 i)]
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∫ z, coord (gradF w z) k ∂(𝒟 i) = coord (popGrad gradF 𝒟 i w) k := by
  have hgw := integrable_popGrad h𝒲 hreg 𝒟 i hf_meas w
  let pk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
  rw [popGrad_def]
  exact pk.integral_comp_comm hgw

/-- On `(𝒵, 𝒟 i)`, each centered gradient coordinate `coord (gradF w z - popGrad gradF 𝒟 i w) k`
at `w ∈ 𝒲` has `HasSubgaussianMGF` with variance proxy `(euclidLipNorm Lcoord) ^ 2`. -/
theorem hasSubgaussianMGF_coord_sub_popGrad {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) [IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ 𝒲) (k : Fin d) :
    HasSubgaussianMGF (fun z ↦ coord (gradF w z - popGrad gradF 𝒟 i w) k)
      ⟨euclidLipNorm Lcoord ^ 2, sq_nonneg _⟩ (𝒟 i) := by
  have : Nonempty 𝒵 := nonempty_of_isProbabilityMeasure (𝒟 i)
  have hm := aemeasurable_coord_gradF hreg 𝒟 i hf_meas w k
  have hb : ∀ᵐ z ∂(𝒟 i), coord (gradF w z) k ∈ Set.Icc (-Lcoord k) (Lcoord k) :=
    Eventually.of_forall fun z ↦ abs_le.mp ((hreg.2.2.2.2 z).2.2 w hw k)
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hm hb
  have hint := integral_coord_gradF_eq ⟨w, hw⟩ hreg 𝒟 i hf_meas w k
  have hfun : (fun z ↦ coord (gradF w z) k - (𝒟 i)[fun z ↦ coord (gradF w z) k]) =
      fun z ↦ coord (gradF w z - popGrad gradF 𝒟 i w) k := by
    ext z
    rw [hint, coord_sub]
  rw [hfun] at hsg
  have hL_nn : 0 ≤ Lcoord k := (hreg.2.2.2.2 (Classical.arbitrary 𝒵)).1 k
  have hparam : (‖Lcoord k - -Lcoord k‖₊ / 2) ^ 2 ≤
      (⟨euclidLipNorm Lcoord ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
    change ((‖Lcoord k - -Lcoord k‖ / 2) ^ 2 : ℝ) ≤ euclidLipNorm Lcoord ^ 2
    rw [show Lcoord k - -Lcoord k = 2 * Lcoord k by ring, Real.norm_of_nonneg (by linarith),
      show 2 * Lcoord k / 2 = Lcoord k by ring]
    exact pow_le_pow_left₀ hL_nn (coord_le_euclidLipNorm
      (hreg.2.2.2.2 (Classical.arbitrary 𝒵)).1 k) 2
  exact hasSubgaussianMGF_mono_param hsg hparam

/-- Under `clientMeasure 𝒟 n i` (`0 < n i`), `coord (localEmpGrad ... w - popGrad ... i w) k` at
`w ∈ 𝒲` has `HasSubgaussianMGF` with variance proxy `euclidLipNorm Lcoord ^ 2 / n i`. -/
theorem hasSubgaussianMGF_localEmpGrad_coord_sub {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (i : Fin m) (hn : 0 < n i)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ 𝒲) (k : Fin d) :
    HasSubgaussianMGF
      (fun samp_i : Fin (n i) → 𝒵 ↦
        coord (localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w) k)
      ⟨euclidLipNorm Lcoord ^ 2 / (n i : ℝ), by positivity⟩ (clientMeasure 𝒟 n i) := by
  let c0 : ℝ≥0 := ⟨euclidLipNorm Lcoord ^ 2, sq_nonneg _⟩
  have hsingle := hasSubgaussianMGF_coord_sub_popGrad hreg 𝒟 i (hf_meas i) hw k
  have hcoord_sg : ∀ j : Fin (n i),
      HasSubgaussianMGF (fun samp_i : Fin (n i) → 𝒵 ↦
        (1 / (n i : ℝ)) * coord (gradF w (samp_i j) - popGrad gradF 𝒟 i w) k)
      (⟨(1 / (n i : ℝ)) ^ 2, sq_nonneg _⟩ * c0) (clientMeasure 𝒟 n i) := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin (n i) ↦ 𝒟 i) j
    have hmap : (clientMeasure 𝒟 n i).map (fun samp_i : Fin (n i) → 𝒵 ↦ samp_i j) = 𝒟 i := by
      rw [clientMeasure_def]
      exact hmp.map_eq
    have h1 : HasSubgaussianMGF
        ((fun z : 𝒵 ↦ coord (gradF w z - popGrad gradF 𝒟 i w) k) ∘
          (fun samp_i : Fin (n i) → 𝒵 ↦ samp_i j))
        c0 (clientMeasure 𝒟 n i) :=
      HasSubgaussianMGF.of_map (measurable_pi_apply j).aemeasurable (by rw [hmap]; exact hsingle)
    exact h1.const_mul (1 / (n i : ℝ))
  have hm_j : ∀ j : Fin (n i),
      AEMeasurable (fun z : 𝒵 ↦
        (1 / (n i : ℝ)) * coord (gradF w z - popGrad gradF 𝒟 i w) k) (𝒟 i) := fun _ ↦
    (((aemeasurable_coord_gradF hreg 𝒟 i (hf_meas i) w k).sub_const
      (coord (popGrad gradF 𝒟 i w) k)).const_mul (1 / (n i : ℝ))).congr
      (Eventually.of_forall fun z ↦ by dsimp only; rw [← coord_sub])
  have hindep : iIndepFun (fun (j : Fin (n i)) (samp_i : Fin (n i) → 𝒵) ↦
      (1 / (n i : ℝ)) * coord (gradF w (samp_i j) - popGrad gradF 𝒟 i w) k)
      (clientMeasure 𝒟 n i) := by
    rw [clientMeasure_def]
    exact iIndepFun_pi hm_j
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
    (c := fun _ ↦ ⟨(1 / (n i : ℝ)) ^ 2, sq_nonneg _⟩ * c0) fun j _ ↦ hcoord_sg j
  have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr hn
  have hsum' : HasSubgaussianMGF
      (fun samp_i : Fin (n i) → 𝒵 ↦
        coord (localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w) k)
      (∑ _j : Fin (n i), (⟨(1 / (n i : ℝ)) ^ 2, sq_nonneg _⟩ * c0))
      (clientMeasure 𝒟 n i) := by
    refine hsum.congr (Eventually.of_forall fun samp_i ↦ ?_)
    dsimp only
    rw [localEmpGrad_def, coord_sub, coord_smul, coord_sum, ← Finset.mul_sum]
    simp_rw [coord_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_sub]
    have hmul_c : (1 / (n i : ℝ)) * ((n i : ℝ) * coord (popGrad gradF 𝒟 i w) k) =
        coord (popGrad gradF 𝒟 i w) k := by
      field_simp [hni_pos.ne']
    rw [hmul_c]
  have hparam : ∑ _j : Fin (n i), (⟨(1 / (n i : ℝ)) ^ 2, sq_nonneg _⟩ * c0) =
      ⟨euclidLipNorm Lcoord ^ 2 / (n i : ℝ), by positivity⟩ := by
    refine NNReal.coe_injective ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul]
    change (n i : ℝ) * ((1 / (n i : ℝ)) ^ 2 * euclidLipNorm Lcoord ^ 2) =
      euclidLipNorm Lcoord ^ 2 / (n i : ℝ)
    field_simp [hni_pos.ne']
  rwa [hparam] at hsum'

/-- Single-client Hoeffding coordinate tail bound under `clientMeasure 𝒟 n i`:
for `n_min ≤ n i`, `0 < n_min`, `0 < euclidLipNorm Lcoord`, `w ∈ 𝒲`, and `0 ≤ r`,
`(clientMeasure 𝒟 n i).real {r ≤ |coord (localEmpGrad ... w - popGrad ... i w) k|} ≤
  2 * exp (- n_min * r ^ 2 / (2 * (euclidLipNorm Lcoord) ^ 2))`. -/
theorem measureReal_localEmpGrad_coord_sub_ge_le {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) {n_min : ℕ} (hn_pos : 0 < n_min) (hn_le : ∀ i, n_min ≤ n i)
    (hLhat : 0 < euclidLipNorm Lcoord) (i : Fin m)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ 𝒲) (k : Fin d) {r : ℝ} (hr : 0 ≤ r) :
    (clientMeasure 𝒟 n i).real
      {samp_i : Fin (n i) → 𝒵 |
        r ≤ |coord (localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w) k|} ≤
      2 * Real.exp (-(n_min : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  have hni : 0 < n i := lt_of_lt_of_le hn_pos (hn_le i)
  have hsg := hasSubgaussianMGF_localEmpGrad_coord_sub hreg 𝒟 hf_meas n i hni hw k
  have hc_pos : (0 : ℝ≥0) < ⟨euclidLipNorm Lcoord ^ 2 / (n i : ℝ), by positivity⟩ := by
    change (0 : ℝ) < euclidLipNorm Lcoord ^ 2 / (n i : ℝ)
    exact div_pos (sq_pos_of_pos hLhat) (Nat.cast_pos.mpr hni)
  have htail := hsg.measure_abs_ge_le hc_pos hr
  change (clientMeasure 𝒟 n i).real
      {samp_i : Fin (n i) → 𝒵 |
        r ≤ |coord (localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w) k|} ≤
      2 * Real.exp (-r ^ 2 / (2 * (euclidLipNorm Lcoord ^ 2 / (n i : ℝ)))) at htail
  have hpow : -r ^ 2 / (2 * (euclidLipNorm Lcoord ^ 2 / (n i : ℝ))) =
      -(n i : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2) := by
    field_simp [(Nat.cast_pos.mpr hni).ne', hLhat.ne']
  rw [hpow] at htail
  refine htail.trans ?_
  have hni_real : (n_min : ℝ) ≤ (n i : ℝ) := Nat.cast_le.mpr (hn_le i)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [sq_nonneg r]

/-- Two-level Hoeffding coordinate tail bound for the `R_good`-mean empirical gradient on
`globalMeasure 𝒟 n`:
for any nonempty `R_good : Finset (Fin m)` (`0 < n_min ≤ n i`), `0 < euclidLipNorm Lcoord`,
`w ∈ 𝒲`, and `0 ≤ r`,
`(globalMeasure 𝒟 n).real
  {r ≤ |(1 / |R_good|) * ∑ i ∈ R_good, coord (empGrad i w - popGrad i w) k|} ≤
  2 * exp (- |R_good| * n_min * r ^ 2 / (2 * (euclidLipNorm Lcoord) ^ 2))`. -/
theorem measureReal_subset_mean_coord_sub_ge_le {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) {n_min : ℕ} (hn_pos : 0 < n_min) (hn_le : ∀ i, n_min ≤ n i)
    (hLhat : 0 < euclidLipNorm Lcoord) (R_good : Finset (Fin m)) (hR : R_good.Nonempty)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ 𝒲) (k : Fin d) {r : ℝ} (hr : 0 ≤ r) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        r ≤ |(1 / (R_good.card : ℝ)) *
          ∑ i ∈ R_good, coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k|} ≤
      2 * Real.exp
        (-(R_good.card : ℝ) * (n_min : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  have hR_pos : (0 : ℝ) < (R_good.card : ℝ) := Nat.cast_pos.mpr hR.card_pos
  have hn_pos_real : (0 : ℝ) < (n_min : ℝ) := Nat.cast_pos.mpr hn_pos
  let c_each : ℝ≥0 :=
    ⟨euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) ^ 2 * (n_min : ℝ)), by positivity⟩
  have hterm_sg : ∀ i : Fin m,
      HasSubgaussianMGF
        (fun samp : (i' : Fin m) → Fin (n i') → 𝒵 ↦
          (1 / (R_good.card : ℝ)) *
            coord (localEmpGrad gradF (n i) (samp i) w - popGrad gradF 𝒟 i w) k)
        c_each (globalMeasure 𝒟 n) := by
    intro i
    have hni : 0 < n i := lt_of_lt_of_le hn_pos (hn_le i)
    have hloc := hasSubgaussianMGF_localEmpGrad_coord_sub hreg 𝒟 hf_meas n i hni hw k
    have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
    have hmap : (globalMeasure 𝒟 n).map
        (fun samp : (i' : Fin m) → Fin (n i') → 𝒵 ↦ samp i) = clientMeasure 𝒟 n i := by
      rw [globalMeasure_def]
      exact hmp.map_eq
    have hlifted : HasSubgaussianMGF
        ((fun samp_i : Fin (n i) → 𝒵 ↦
          coord (localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w) k) ∘
          (fun samp : (i' : Fin m) → Fin (n i') → 𝒵 ↦ samp i))
        ⟨euclidLipNorm Lcoord ^ 2 / (n i : ℝ), by positivity⟩ (globalMeasure 𝒟 n) :=
      HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable (by rw [hmap]; exact hloc)
    have hscaled := hlifted.const_mul (1 / (R_good.card : ℝ))
    have hle : ⟨(1 / (R_good.card : ℝ)) ^ 2, sq_nonneg _⟩ *
        ⟨euclidLipNorm Lcoord ^ 2 / (n i : ℝ), by positivity⟩ ≤ c_each := by
      change (1 / (R_good.card : ℝ)) ^ 2 * (euclidLipNorm Lcoord ^ 2 / (n i : ℝ)) ≤
          euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) ^ 2 * (n_min : ℝ))
      have hni_real : (n_min : ℝ) ≤ (n i : ℝ) := Nat.cast_le.mpr (hn_le i)
      rw [show (1 / (R_good.card : ℝ)) ^ 2 * (euclidLipNorm Lcoord ^ 2 / (n i : ℝ)) =
          euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) ^ 2 * (n i : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hni_real (sq_nonneg _))
    exact hasSubgaussianMGF_mono_param hscaled hle
  have hm_local : ∀ i : Fin m,
      AEMeasurable (fun samp_i : Fin (n i) → 𝒵 ↦
        (1 / (R_good.card : ℝ)) *
          coord (localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w) k)
        (clientMeasure 𝒟 n i) := fun i ↦ by
    have hni : 0 < n i := lt_of_lt_of_le hn_pos (hn_le i)
    have hloc := hasSubgaussianMGF_localEmpGrad_coord_sub hreg 𝒟 hf_meas n i hni hw k
    exact hloc.aemeasurable.const_mul _
  have hindep : iIndepFun (fun (i : Fin m) (samp : (i' : Fin m) → Fin (n i') → 𝒵) ↦
      (1 / (R_good.card : ℝ)) *
        coord (localEmpGrad gradF (n i) (samp i) w - popGrad gradF 𝒟 i w) k)
      (globalMeasure 𝒟 n) := by
    rw [globalMeasure_def]
    exact iIndepFun_pi hm_local
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := R_good)
    (c := fun _ ↦ c_each) fun i _ ↦ hterm_sg i
  have hsum' : HasSubgaussianMGF
      (fun samp : (i : Fin m) → Fin (n i) → 𝒵 ↦ (1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k)
      (∑ _i ∈ R_good, c_each) (globalMeasure 𝒟 n) := by
    refine hsum.congr (Eventually.of_forall fun samp ↦ ?_)
    dsimp only
    rw [Finset.mul_sum]
    rfl
  have hc_sum : ∑ _i ∈ R_good, c_each =
      ⟨euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) * (n_min : ℝ)), by positivity⟩ := by
    refine NNReal.coe_injective ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (R_good.card : ℝ) *
        (euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) ^ 2 * (n_min : ℝ))) =
      euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) * (n_min : ℝ))
    field_simp [hR_pos.ne', hn_pos_real.ne']
  rw [hc_sum] at hsum'
  have hc_pos : (0 : ℝ≥0) <
      ⟨euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) * (n_min : ℝ)), by positivity⟩ := by
    change (0 : ℝ) < euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) * (n_min : ℝ))
    exact div_pos (sq_pos_of_pos hLhat) (mul_pos hR_pos hn_pos_real)
  have htail := hsum'.measure_abs_ge_le hc_pos hr
  refine htail.trans_eq ?_
  congr 2
  change -r ^ 2 / (2 * (euclidLipNorm Lcoord ^ 2 / ((R_good.card : ℝ) * (n_min : ℝ)))) =
      -(R_good.card : ℝ) * (n_min : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)
  field_simp [hR_pos.ne', hn_pos_real.ne', hLhat.ne']

end SubgaussianHoeffding

/-! ### 3. Uniform Net Events and Deterministic Bounds (`lem:trmean`, `lem:conv_node_int`) -/

section NetDiscretizationAndBounds

/-- Finite-net gradient deviation event for a single client `i` on `N : Finset _`: some net point
`v ∈ N` and coordinate `k : Fin d` fails `|coord (localEmpGrad ... v - popGrad ... i v) k| < r`. -/
def nodeNetBadEvent {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ) (i : Fin m)
    (N : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) : Set (Fin (n i) → 𝒵) :=
  {samp_i | ∃ v ∈ N, ∃ k : Fin d,
    r ≤ |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k|}

/-- Definitional unfolding of `nodeNetBadEvent`. -/
theorem nodeNetBadEvent_def {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ) (i : Fin m)
    (N : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    nodeNetBadEvent gradF 𝒟 n i N r =
      {samp_i | ∃ v ∈ N, ∃ k : Fin d,
        r ≤ |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k|} := rfl

/-- `nodeNetBadEvent` is `NullMeasurableSet` under `clientMeasure 𝒟 n i`. -/
theorem nullMeasurableSet_nodeNetBadEvent {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (i : Fin m)
    (N : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    NullMeasurableSet (nodeNetBadEvent gradF 𝒟 n i N r) (clientMeasure 𝒟 n i) := by
  have heq : nodeNetBadEvent gradF 𝒟 n i N r =
      ⋃ v ∈ N, ⋃ k : Fin d,
        {samp_i : Fin (n i) → 𝒵 |
          r ≤ |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k|} := by
    ext samp_i
    simp [nodeNetBadEvent_def]
  rw [heq]
  refine NullMeasurableSet.biUnion N.countable_toSet fun v _ ↦ ?_
  refine NullMeasurableSet.iUnion fun k ↦ ?_
  have hg : AEMeasurable
      (fun samp_i : Fin (n i) → 𝒵 ↦
        |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k|)
      (clientMeasure 𝒟 n i) := by
    have hcoord_j : ∀ j : Fin (n i),
        AEMeasurable (fun samp_i : Fin (n i) → 𝒵 ↦ coord (gradF v (samp_i j)) k)
          (clientMeasure 𝒟 n i) := fun j ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin (n i) ↦ 𝒟 i) j
      have hsub := aemeasurable_coord_gradF hreg 𝒟 i (hf_meas i) v k
      rw [clientMeasure_def]
      exact hsub.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have hsum' :=
      ((Finset.aemeasurable_sum Finset.univ fun j _ ↦ hcoord_j j).const_mul
        (1 / (n i : ℝ))).sub_const (coord (popGrad gradF 𝒟 i v) k)
    refine (continuous_abs.measurable.comp_aemeasurable hsum').congr
      (Eventually.of_forall fun samp_i ↦ ?_)
    simp [Finset.sum_apply, localEmpGrad_def]
  exact nullMeasurableSet_le aemeasurable_const hg

/-- Volumetric union bound for `nodeNetBadEvent`:
`(clientMeasure 𝒟 n i).real (nodeNetBadEvent ... N r) ≤
  2 * d * (1 + 2 * D / δ) ^ d * exp (- n_min * r ^ 2 / (2 * L̂ ^ 2))`. -/
theorem measureReal_nodeNetBadEvent_le {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D δ : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) {n_min : ℕ} (hn_pos : 0 < n_min) (hn_le : ∀ i, n_min ≤ n i)
    (hLhat : 0 < euclidLipNorm Lcoord) (i : Fin m)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hNW : (N : Set _) ⊆ 𝒲)
    (hNcard : (N.card : ℝ) ≤ (1 + 2 * D / δ) ^ d)
    {r : ℝ} (hr : 0 ≤ r) :
    (clientMeasure 𝒟 n i).real (nodeNetBadEvent gradF 𝒟 n i N r) ≤
      2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        Real.exp (-(n_min : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  have hsub : nodeNetBadEvent gradF 𝒟 n i N r =
      ⋃ v ∈ N, ⋃ k : Fin d,
        {samp_i : Fin (n i) → 𝒵 |
          r ≤ |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k|} := by
    ext samp_i
    simp [nodeNetBadEvent_def]
  rw [hsub]
  let p_tail : ℝ :=
    2 * Real.exp (-(n_min : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
  calc
    (clientMeasure 𝒟 n i).real
        (⋃ v ∈ N, ⋃ k : Fin d,
          {samp_i | r ≤ |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k|})
      ≤ ∑ v ∈ N, (clientMeasure 𝒟 n i).real
          (⋃ k : Fin d,
            {samp_i | r ≤ |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k|}) :=
        measureReal_biUnion_finset_le N _
    _ ≤ ∑ v ∈ N, ∑ k : Fin d, (clientMeasure 𝒟 n i).real
          {samp_i | r ≤ |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k|} :=
        Finset.sum_le_sum fun v _ ↦ measureReal_iUnion_fintype_le _
    _ ≤ ∑ _v ∈ N, ∑ _k : Fin d, p_tail := by
        refine Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun k _ ↦ ?_
        exact measureReal_localEmpGrad_coord_sub_ge_le hreg 𝒟 hf_meas n hn_pos hn_le hLhat i
          (hNW hv) k hr
    _ = (N.card : ℝ) * (d : ℝ) * p_tail := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (1 + 2 * D / δ) ^ d * (d : ℝ) * p_tail := by
        gcongr
    _ = 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
          Real.exp (-(n_min : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
        dsimp only [p_tail]
        ring

/-- Finite-net bad event on `globalMeasure 𝒟 n` for cluster `S` with good subset `R_good` on
net `N`: either the `R_good`-mean gradient deviation at some `(v, k)` is at least `r`, or some
good client `i ∈ R_good` at `(v, k)` has empirical gradient deviation at least `s`. -/
def clusterNetBadEvent {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ)
    (R_good : Finset (Fin m)) (N : Finset (EuclideanSpace ℝ (Fin d))) (r s : ℝ) :
    Set ((i : Fin m) → Fin (n i) → 𝒵) :=
  {samp |
    (∃ v ∈ N, ∃ k : Fin d,
      r ≤ |(1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|) ∨
    (∃ i ∈ R_good, samp i ∈ nodeNetBadEvent gradF 𝒟 n i N s)}

/-- Definitional unfolding of `clusterNetBadEvent`. -/
theorem clusterNetBadEvent_def {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ)
    (R_good : Finset (Fin m)) (N : Finset (EuclideanSpace ℝ (Fin d))) (r s : ℝ) :
    clusterNetBadEvent gradF 𝒟 n R_good N r s =
      {samp |
        (∃ v ∈ N, ∃ k : Fin d,
          r ≤ |(1 / (R_good.card : ℝ)) *
            ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|) ∨
        (∃ i ∈ R_good, samp i ∈ nodeNetBadEvent gradF 𝒟 n i N s)} := rfl

/-- `clusterNetBadEvent` is `NullMeasurableSet` under `globalMeasure 𝒟 n`. -/
theorem nullMeasurableSet_clusterNetBadEvent {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (R_good : Finset (Fin m))
    (N : Finset (EuclideanSpace ℝ (Fin d))) (r s : ℝ) :
    NullMeasurableSet (clusterNetBadEvent gradF 𝒟 n R_good N r s) (globalMeasure 𝒟 n) := by
  have heq : clusterNetBadEvent gradF 𝒟 n R_good N r s =
      (⋃ v ∈ N, ⋃ k : Fin d,
        {samp | r ≤ |(1 / (R_good.card : ℝ)) *
          ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|}) ∪
      (⋃ i ∈ R_good, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N s) := by
    ext samp
    simp [clusterNetBadEvent_def]
  rw [heq]
  refine NullMeasurableSet.union ?_ ?_
  · refine NullMeasurableSet.biUnion N.countable_toSet fun v _ ↦ NullMeasurableSet.iUnion fun k ↦ ?_
    have hm : AEMeasurable (fun samp : (i : Fin m) → Fin (n i) → 𝒵 ↦
        |(1 / (R_good.card : ℝ)) *
          ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|)
        (globalMeasure 𝒟 n) := by
      have hterm : ∀ i : Fin m,
          AEMeasurable (fun samp : (i' : Fin m) → Fin (n i') → 𝒵 ↦
            coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k)
            (globalMeasure 𝒟 n) := fun i ↦ by
        have hj : ∀ j : Fin (n i),
            AEMeasurable (fun samp : (i' : Fin m) → Fin (n i') → 𝒵 ↦
              coord (gradF v (samp i j)) k) (globalMeasure 𝒟 n) := fun j ↦ by
          have h1 := aemeasurable_coord_gradF hreg 𝒟 i (hf_meas i) v k
          have hmp₁ := measurePreserving_eval (fun i' ↦ clientMeasure 𝒟 n i') i
          have hmp₂ := measurePreserving_eval (fun _ : Fin (n i) ↦ 𝒟 i) j
          have h12 : AEMeasurable (fun samp_i : Fin (n i) → 𝒵 ↦
              coord (gradF v (samp_i j)) k) (clientMeasure 𝒟 n i) := by
            rw [clientMeasure_def]
            exact h1.comp_quasiMeasurePreserving hmp₂.quasiMeasurePreserving
          rw [globalMeasure_def]
          exact h12.comp_quasiMeasurePreserving hmp₁.quasiMeasurePreserving
        have hsum := ((Finset.aemeasurable_sum Finset.univ fun j _ ↦ hj j).const_mul
          (1 / (n i : ℝ))).sub_const (coord (popGrad gradF 𝒟 i v) k)
        refine hsum.congr (Eventually.of_forall fun samp ↦ ?_)
        simp [Finset.sum_apply, localEmpGrad_def]
      have houter := (Finset.aemeasurable_sum R_good fun i _ ↦ hterm i).const_mul
        (1 / (R_good.card : ℝ))
      refine (continuous_abs.measurable.comp_aemeasurable houter).congr
        (Eventually.of_forall fun samp ↦ ?_)
      simp [Finset.sum_apply]
    exact nullMeasurableSet_le aemeasurable_const hm
  · refine NullMeasurableSet.biUnion R_good.countable_toSet fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
    have hnode := nullMeasurableSet_nodeNetBadEvent hreg 𝒟 hf_meas n i N s
    rw [globalMeasure_def]
    exact hnode.preimage hmp.quasiMeasurePreserving

/-- Volumetric union bound for `clusterNetBadEvent` (`lem:trmean` tail):
if `R_good ⊆ S`, `R_good.Nonempty`, `((S \ R_good).card : ℝ) ≤ α * S.card` (`α < 1`),
`0 < n_min ≤ n i`, `0 < euclidLipNorm Lcoord`, and `0 ≤ r, s`, then
`(globalMeasure 𝒟 n).real (clusterNetBadEvent ... R_good N r s) ≤
  2 * d * (1 + 2 * D / δ) ^ d *
    (exp (- (1 - α) * S.card * n_min * r^2 / (2 L̂^2)) +
      S.card * exp (- n_min * s^2 / (2 L̂^2)))`. -/
theorem measureReal_clusterNetBadEvent_le {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D δ α : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D)
    (n : Fin m → ℕ) {n_min : ℕ} (hn_pos : 0 < n_min) (hn_le : ∀ i, n_min ≤ n i)
    (hLhat : 0 < euclidLipNorm Lcoord)
    {S R_good : Finset (Fin m)} (hRsub : R_good ⊆ S) (hRne : R_good.Nonempty)
    (hbad : ((S \ R_good).card : ℝ) ≤ α * (S.card : ℝ))
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hNW : (N : Set _) ⊆ 𝒲) {r s : ℝ}
    (hδ : 0 < δ) (hNcard : (N.card : ℝ) ≤ (1 + 2 * D / δ) ^ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (globalMeasure 𝒟 n).real (clusterNetBadEvent gradF 𝒟 n R_good N r s) ≤
      2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        (Real.exp (-(1 - α) * (S.card : ℝ) * (n_min : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) +
          (S.card : ℝ) * Real.exp (-(n_min : ℝ) * s ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))) := by
  let E_mean : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    ⋃ v ∈ N, ⋃ k : Fin d,
      {samp | r ≤ |(1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|}
  let E_pt : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    ⋃ i ∈ R_good, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N s
  have hsub : clusterNetBadEvent gradF 𝒟 n R_good N r s = E_mean ∪ E_pt := by
    ext samp
    simp [clusterNetBadEvent_def, E_mean, E_pt]
  have hsplit : (globalMeasure 𝒟 n).real (E_mean ∪ E_pt) ≤
      (globalMeasure 𝒟 n).real E_mean + (globalMeasure 𝒟 n).real E_pt :=
    measureReal_union_le E_mean E_pt
  have hR_lower : (1 - α) * (S.card : ℝ) ≤ (R_good.card : ℝ) := by
    have hpart : (S \ R_good).card + R_good.card = S.card := by
      rw [← Finset.card_sdiff_add_card_inter S R_good, Finset.inter_eq_right.mpr hRsub]
    have hpart_r : ((S \ R_good).card : ℝ) + (R_good.card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hmean_bound : (globalMeasure 𝒟 n).real E_mean ≤
      2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        Real.exp (-(1 - α) * (S.card : ℝ) * (n_min : ℝ) * r ^ 2 /
          (2 * euclidLipNorm Lcoord ^ 2)) := by
    let p_m := 2 * Real.exp
      (-(1 - α) * (S.card : ℝ) * (n_min : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
    calc
      (globalMeasure 𝒟 n).real E_mean
        ≤ ∑ v ∈ N, (globalMeasure 𝒟 n).real
            (⋃ k : Fin d, {samp | r ≤ |(1 / (R_good.card : ℝ)) *
              ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|}) :=
          measureReal_biUnion_finset_le N _
      _ ≤ ∑ v ∈ N, ∑ k : Fin d, (globalMeasure 𝒟 n).real
            {samp | r ≤ |(1 / (R_good.card : ℝ)) *
              ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|} :=
          Finset.sum_le_sum fun v _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v ∈ N, ∑ _k : Fin d, p_m := by
          refine Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun k _ ↦ ?_
          refine (measureReal_subset_mean_coord_sub_ge_le hreg 𝒟 hf_meas n hn_pos hn_le hLhat
            R_good hRne (hNW hv) k hr).trans ?_
          dsimp only [p_m]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnr : 0 ≤ (n_min : ℝ) * r ^ 2 := by positivity
          nlinarith
      _ = (N.card : ℝ) * (d : ℝ) * p_m := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (1 + 2 * D / δ) ^ d * (d : ℝ) * p_m := by
          gcongr
      _ = 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
            Real.exp (-(1 - α) * (S.card : ℝ) * (n_min : ℝ) * r ^ 2 /
              (2 * euclidLipNorm Lcoord ^ 2)) := by
          dsimp only [p_m]
          ring
  have hpt_bound : (globalMeasure 𝒟 n).real E_pt ≤
      2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        ((S.card : ℝ) * Real.exp (-(n_min : ℝ) * s ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))) := by
    let p_s := 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
      Real.exp (-(n_min : ℝ) * s ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
    have hR_le_S : (R_good.card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hRsub)
    calc
      (globalMeasure 𝒟 n).real E_pt
        ≤ ∑ i ∈ R_good, (globalMeasure 𝒟 n).real
            (Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N s) :=
          measureReal_biUnion_finset_le R_good _
      _ = ∑ i ∈ R_good, (clientMeasure 𝒟 n i).real (nodeNetBadEvent gradF 𝒟 n i N s) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
          rw [globalMeasure_def, Measure.real, Measure.real,
            hmp.measure_preimage (nullMeasurableSet_nodeNetBadEvent hreg 𝒟 hf_meas n i N s)]
      _ ≤ ∑ _i ∈ R_good, p_s := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact measureReal_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos hn_le hLhat i hNW
            hNcard hs
      _ = (R_good.card : ℝ) * p_s := by simp
      _ ≤ (S.card : ℝ) * p_s := by
          refine mul_le_mul_of_nonneg_right hR_le_S ?_
          dsimp only [p_s]
          have hD_nn : 0 ≤ 1 + 2 * D / δ :=
            add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ.le)
          positivity
      _ = 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
            ((S.card : ℝ) * Real.exp (-(n_min : ℝ) * s ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))) := by
          dsimp only [p_s]
          ring
  rw [hsub]
  linarith [hsplit, hmean_bound, hpt_bound]

private lemma norm_lt_sqrt_mul_of_forall_abs_coord_lt {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) {r : ℝ} (h : ∀ k : Fin d, |coord u k| < r) :
    ‖u‖ < Real.sqrt d * r := by
  have hd_pos : 0 < d := NeZero.pos d
  let k₀ : Fin d := ⟨0, hd_pos⟩
  have hr_pos : 0 < r := (abs_nonneg (coord u k₀)).trans_lt (h k₀)
  have hsq : ∑ k : Fin d, coord u k ^ 2 < ∑ _k : Fin d, r ^ 2 := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h k).le 2
    · rw [← sq_abs]
      exact sq_lt_sq' (by linarith [abs_nonneg (coord u k₀), h k₀]) (h k₀)
  rw [← norm_sq_eq_sum_coord_sq] at hsq
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsq
  rw [← Real.sqrt_sq (norm_nonneg u)]
  calc
    Real.sqrt (‖u‖ ^ 2) < Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    _ = Real.sqrt d * Real.sqrt (r ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * r := by rw [Real.sqrt_sq hr_pos.le]

/-- Single-client uniform gradient approximation over `𝒲` outside `nodeNetBadEvent`:
if `samp_i ∉ nodeNetBadEvent gradF 𝒟 n i N r` (`[NeZero d]`) and `N` is a `δ`-cover of `𝒲`,
then every `w ∈ 𝒲` satisfies `‖localEmpGrad ... samp_i w - popGrad ... i w‖ < √d * r + 2 * L * δ`.
-/
theorem norm_localEmpGrad_sub_popGrad_lt_of_notMem_nodeNetBadEvent {d m : ℕ} [NeZero d]
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L δ : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (n : Fin m → ℕ) (i : Fin m)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hNcov : ∀ w ∈ 𝒲, ∃ v ∈ N, ‖w - v‖ ≤ δ)
    {r : ℝ} {samp_i : Fin (n i) → 𝒵} (hsamp : samp_i ∉ nodeNetBadEvent gradF 𝒟 n i N r)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ 𝒲) :
    ‖localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w‖ < Real.sqrt d * r + 2 * L * δ := by
  obtain ⟨v, hvN, hvdist⟩ := hNcov w hw
  have hnet : ∀ k : Fin d,
      |coord (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) k| < r := by
    intro k
    by_contra hge
    exact hsamp ⟨v, hvN, k, le_of_not_gt hge⟩
  have hnet_norm :
      ‖localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v‖ < Real.sqrt d * r :=
    norm_lt_sqrt_mul_of_forall_abs_coord_lt _ hnet
  have : Nonempty 𝒵 := nonempty_of_isProbabilityMeasure (𝒟 i)
  let dummySamp : (i' : Fin m) → Fin (n i') → 𝒵 := fun i' ↦
    if h : i' = i then h ▸ samp_i else fun _ ↦ Classical.arbitrary 𝒵
  have hemp_smooth :
      ‖localEmpGrad gradF (n i) samp_i w - localEmpGrad gradF (n i) samp_i v‖ ≤ L * δ := by
    have hsm := (hasLipschitzGrad_empLoss hreg n dummySamp i).lipschitz w v
    have heq_u : ∀ u, empGrad gradF n dummySamp i u = localEmpGrad gradF (n i) samp_i u := by
      intro u
      simp only [empGrad_def, localEmpGrad_def, dummySamp]
      simp
    rw [heq_u w, heq_u v] at hsm
    exact hsm.trans (mul_le_mul_of_nonneg_left hvdist hreg.2.1.le)
  have hpop_smooth : ‖popGrad gradF 𝒟 i v - popGrad gradF 𝒟 i w‖ ≤ L * δ := by
    have hsm := (hasLipschitzGrad_popLoss hreg 𝒟 i (hf_meas i) (hf_int i)).lipschitz v w
    rw [norm_sub_rev w v] at hvdist
    exact hsm.trans (mul_le_mul_of_nonneg_left hvdist hreg.2.1.le)
  have htri : ‖localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w‖ ≤
      ‖localEmpGrad gradF (n i) samp_i w - localEmpGrad gradF (n i) samp_i v‖ +
        ‖localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v‖ +
        ‖popGrad gradF 𝒟 i v - popGrad gradF 𝒟 i w‖ := by
    calc
      ‖localEmpGrad gradF (n i) samp_i w - popGrad gradF 𝒟 i w‖
        = ‖(localEmpGrad gradF (n i) samp_i w - localEmpGrad gradF (n i) samp_i v) +
            (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v) +
            (popGrad gradF 𝒟 i v - popGrad gradF 𝒟 i w)‖ := by
          congr 1; abel
      _ ≤ ‖(localEmpGrad gradF (n i) samp_i w - localEmpGrad gradF (n i) samp_i v) +
            (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v)‖ +
            ‖popGrad gradF 𝒟 i v - popGrad gradF 𝒟 i w‖ := norm_add_le _ _
      _ ≤ _ := by
          linarith [norm_add_le
            (localEmpGrad gradF (n i) samp_i w - localEmpGrad gradF (n i) samp_i v)
            (localEmpGrad gradF (n i) samp_i v - popGrad gradF 𝒟 i v)]
  linarith

/-- Single-client iterate error bound (`lem:conv_node_int` deterministic core):
if `samp i ∉ nodeNetBadEvent gradF 𝒟 n i N r`, `0 ≤ η ≤ 1 / L`, and `w₀ ∈ 𝒲`, then
`‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖ ≤
  (1 - μ * η) ^ (T / 2 : ℝ) * D + (2 / μ) * (√d * r + 2 * L * δ)`. -/
theorem norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent {d m : ℕ} [NeZero d]
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D δ η r : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲)
    (n : Fin m → ℕ) (i : Fin m)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hNcov : ∀ w ∈ 𝒲, ∃ v ∈ N, ‖w - v‖ ≤ δ)
    {samp : (i' : Fin m) → Fin (n i') → 𝒵}
    (hsamp : samp i ∉ nodeNetBadEvent gradF 𝒟 n i N r) (T : ℕ) :
    ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D + (2 / μ) * (Real.sqrt d * r + 2 * L * δ) := by
  have hF_conv := strongConvexOn_popLoss hreg 𝒟 i (hf_meas i) (hf_int i)
  have hF_smooth := hasLipschitzGrad_popLoss hreg 𝒟 i (hf_meas i) (hf_int i)
  have hF_cont := hF_smooth.continuous
  have hwi_mem : nodeMinimizer f 𝒟 𝒲 i ∈ 𝒲 := by
    rw [nodeMinimizer_def]; exact argminOn_mem h𝒲 hF_cont.continuousOn
  have hwi_min : IsMinOn (popLoss f 𝒟 i) 𝒲 (nodeMinimizer f 𝒟 𝒲 i) := by
    rw [nodeMinimizer_def]; exact argminOn_isMinOn h𝒲 hF_cont.continuousOn
  have hΛ0 : 0 ≤ Real.sqrt d * r + 2 * L * δ := by positivity [hreg.2.1.le]
  refine norm_localTrainGD_sub_le h𝒲 hreg.1 hreg.2.1 hF_conv hF_smooth hη0 hηL hwi_mem hwi_min hw₀
    i hΛ0 (fun w hw ↦ ?_) T
  rw [empGrad_eq_localEmpGrad]
  exact (norm_localEmpGrad_sub_popGrad_lt_of_notMem_nodeNetBadEvent hreg 𝒟 hf_meas hf_int n i
    hNcov hsamp hw).le

/-- Uniform gradient deviation bound for `trimmedMeanFinset` outside `clusterNetBadEvent`:
if `R_good ⊆ S` (`R_good.Nonempty`, `((S \ R_good).card : ℝ) ≤ β * S.card`, `0 ≤ β < 1/2`),
intra-cluster population gradient heterogeneity on `R_good` satisfies
`|coord (popGrad ... i w - clusterPopGrad ... c' w) k| ≤ H_grad`, and
`samp ∉ clusterNetBadEvent ... R_good N r s`, then for EVERY `w ∈ 𝒲`,
`‖trimmedMeanFinset β S (fun i ↦ empGrad gradF n samp i w) - clusterPopGrad gradF 𝒟 CStar c' w‖ ≤
  √d * ((r + 3 * β * s) / (1 - 2 * β) + ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ + H_grad))`.
-/
theorem norm_trimmedMean_empGrad_sub_clusterPopGrad_le {d m C : ℕ}
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L δ β H_grad r s : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (hδ : 0 ≤ δ) (hH : 0 ≤ H_grad) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (CStar : Fin m → Fin C) (c' : Fin C)
    (S R_good : Finset (Fin m)) (hS : S.Nonempty) (hRsub : R_good ⊆ S) (hRne : R_good.Nonempty)
    (hbad : ((S \ R_good).card : ℝ) ≤ β * (S.card : ℝ))
    (hhet : ∀ w ∈ 𝒲, ∀ i ∈ R_good, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k| ≤ H_grad)
    (n : Fin m → ℕ)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hNcov : ∀ w ∈ 𝒲, ∃ v ∈ N, ‖w - v‖ ≤ δ)
    {samp : (i : Fin m) → Fin (n i) → 𝒵}
    (hsamp : samp ∉ clusterNetBadEvent gradF 𝒟 n R_good N r s)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ 𝒲) :
    ‖trimmedMeanFinset β S (fun i ↦ empGrad gradF n samp i w) -
        clusterPopGrad gradF 𝒟 CStar c' w‖ ≤
      Real.sqrt d *
        ((r + 3 * β * s) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ + H_grad)) := by
  obtain ⟨v, hvN, hvdist⟩ := hNcov w hw
  have hmean_net : ∀ k : Fin d,
      |(1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| < r := by
    intro k
    by_contra hge
    exact hsamp (Or.inl ⟨v, hvN, k, le_of_not_gt hge⟩)
  have hpt_net : ∀ i ∈ R_good, ∀ k : Fin d,
      |coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| < s := by
    intro i hi k
    by_contra hge
    exact hsamp (Or.inr ⟨i, hi, v, hvN, k, le_of_not_gt hge⟩)
  have hdiff_i : ∀ i : Fin m, ∀ k : Fin d,
      |coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
        coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| ≤ 2 * L * δ := by
    intro i k
    have heq : coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
        coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k =
        coord ((empGrad gradF n samp i w - empGrad gradF n samp i v) +
          (popGrad gradF 𝒟 i v - popGrad gradF 𝒟 i w)) k := by
      simp [coord_add, coord_sub]
      ring
    rw [heq]
    have h1 := (abs_coord_le_norm _ k).trans
      (norm_add_le (empGrad gradF n samp i w - empGrad gradF n samp i v)
        (popGrad gradF 𝒟 i v - popGrad gradF 𝒟 i w))
    have hemp_sm := (hasLipschitzGrad_empLoss hreg n samp i).lipschitz w v
    have hpop_sm := (hasLipschitzGrad_popLoss hreg 𝒟 i (hf_meas i) (hf_int i)).lipschitz v w
    have hpop_sm' : ‖popGrad gradF 𝒟 i v - popGrad gradF 𝒟 i w‖ ≤ L * δ := by
      rw [norm_sub_rev w v] at hvdist
      exact hpop_sm.trans (mul_le_mul_of_nonneg_left hvdist hreg.2.1.le)
    have hemp_sm' : ‖empGrad gradF n samp i w - empGrad gradF n samp i v‖ ≤ L * δ :=
      hemp_sm.trans (mul_le_mul_of_nonneg_left hvdist hreg.2.1.le)
    linarith
  let r' : ℝ := r + 2 * L * δ + H_grad
  let s' : ℝ := s + 2 * L * δ + H_grad
  have hr' : 0 ≤ r' := by positivity [hreg.2.1.le]
  have hs' : 0 ≤ s' := by positivity [hreg.2.1.le]
  have hmean' : ∀ k : Fin d,
      |(1 / (R_good.card : ℝ)) * ∑ i ∈ R_good,
        coord (empGrad gradF n samp i w - clusterPopGrad gradF 𝒟 CStar c' w) k| ≤ r' := by
    intro k
    have hR_pos : (0 : ℝ) < (R_good.card : ℝ) := Nat.cast_pos.mpr hRne.card_pos
    have hdecomp : (1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (empGrad gradF n samp i w - clusterPopGrad gradF 𝒟 CStar c' w) k =
        ((1 / (R_good.card : ℝ)) *
          ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k) +
        ((1 / (R_good.card : ℝ)) *
          ∑ i ∈ R_good, (coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
            coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k)) +
        ((1 / (R_good.card : ℝ)) *
          ∑ i ∈ R_good, coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k) := by
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [coord_sub]
    rw [hdecomp]
    have htri1 := abs_add_le
      (((1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k) +
      ((1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, (coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
          coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k)))
      ((1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k)
    have htri2 := abs_add_le
      ((1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k)
      ((1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, (coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
          coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k))
    have hb1 := (hmean_net k).le
    have hb2 : |(1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, (coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
          coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k)| ≤ 2 * L * δ := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
      calc
        (1 / (R_good.card : ℝ)) * |∑ i ∈ R_good, _|
          ≤ (1 / (R_good.card : ℝ)) * ∑ i ∈ R_good,
              |coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
                coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (R_good.card : ℝ)) * ∑ _i ∈ R_good, (2 * L * δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiff_i i k) (by positivity)
        _ = 2 * L * δ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            field_simp [hR_pos.ne']
    have hb3 : |(1 / (R_good.card : ℝ)) *
        ∑ i ∈ R_good, coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k| ≤
        H_grad := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
      calc
        (1 / (R_good.card : ℝ)) * |∑ i ∈ R_good, _|
          ≤ (1 / (R_good.card : ℝ)) * ∑ i ∈ R_good,
              |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (R_good.card : ℝ)) * ∑ _i ∈ R_good, H_grad :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hhet w hw i hi k)
              (by positivity)
        _ = H_grad := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            field_simp [hR_pos.ne']
    linarith
  have hpt' : ∀ i ∈ R_good, ∀ k : Fin d,
      |coord (empGrad gradF n samp i w - clusterPopGrad gradF 𝒟 CStar c' w) k| ≤ s' := by
    intro i hi k
    have heq : coord (empGrad gradF n samp i w - clusterPopGrad gradF 𝒟 CStar c' w) k =
        coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k +
        (coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
          coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k) +
        coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k := by
      simp [coord_sub]
    rw [heq]
    have htri1 := abs_add_le
      (coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k +
        (coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
          coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k))
      (coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k)
    have htri2 := abs_add_le (coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k)
      (coord (empGrad gradF n samp i w - popGrad gradF 𝒟 i w) k -
        coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k)
    linarith [(hpt_net i hi k).le, hdiff_i i k, hhet w hw i hi k]
  have htm := trimmedMeanFinset_norm_sub_le S hS hβ0 hβ1 (fun i ↦ empGrad gradF n samp i w)
    (clusterPopGrad gradF 𝒟 CStar c' w) R_good hRsub hbad hr' hs' hmean' hpt'
  refine htm.trans_eq ?_
  congr 1
  dsimp only [r', s']
  have hden : (1 - 2 * β) ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Deterministic cluster iterate error bound outside `clusterNetBadEvent`:
under the assumptions of `norm_trimmedMean_empGrad_sub_clusterPopGrad_le`, with `[NeZero d]`,
`(hc' : (clusterNodes CStar c').Nonempty)`, `0 ≤ η ≤ 1 / L`, and `w₀ ∈ 𝒲`,
`‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ S - clusterMinimizer f 𝒟 𝒲 CStar c'‖ ≤
  (1 - μ * η) ^ (T / 2 : ℝ) * D +
    (2 / μ) * (√d * ((r + 3 * β * s) / (1 - 2 * β) +
      ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ + H_grad)))`. -/
theorem norm_trimmedMeanGD_sub_clusterMinimizer_le {d m C : ℕ} [NeZero d]
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D δ β η H_grad r s : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hδ : 0 ≤ δ) (hH : 0 ≤ H_grad) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲)
    (CStar : Fin m → Fin C) (c' : Fin C) (hc' : (clusterNodes CStar c').Nonempty)
    (S R_good : Finset (Fin m)) (hS : S.Nonempty) (hRsub : R_good ⊆ S) (hRne : R_good.Nonempty)
    (hbad : ((S \ R_good).card : ℝ) ≤ β * (S.card : ℝ))
    (hhet : ∀ w ∈ 𝒲, ∀ i ∈ R_good, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k| ≤ H_grad)
    (n : Fin m → ℕ)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hNcov : ∀ w ∈ 𝒲, ∃ v ∈ N, ‖w - v‖ ≤ δ)
    {samp : (i : Fin m) → Fin (n i) → 𝒵}
    (hsamp : samp ∉ clusterNetBadEvent gradF 𝒟 n R_good N r s) (T : ℕ) :
    ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ S - clusterMinimizer f 𝒟 𝒲 CStar c'‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r + 3 * β * s) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ + H_grad))) := by
  have hFc_conv := strongConvexOn_clusterPopLoss hreg 𝒟 hf_meas hf_int CStar c' hc'
  have hFc_smooth := hasLipschitzGrad_clusterPopLoss hreg 𝒟 hf_meas hf_int CStar c'
  have hFc_cont := hFc_smooth.continuous
  have hwc_mem : clusterMinimizer f 𝒟 𝒲 CStar c' ∈ 𝒲 := by
    rw [clusterMinimizer_def]; exact argminOn_mem h𝒲 hFc_cont.continuousOn
  have hwc_min : IsMinOn (clusterPopLoss f 𝒟 CStar c') 𝒲 (clusterMinimizer f 𝒟 𝒲 CStar c') := by
    rw [clusterMinimizer_def]; exact argminOn_isMinOn h𝒲 hFc_cont.continuousOn
  have hden : 0 < 1 - 2 * β := by linarith
  have hΛ0 : 0 ≤ Real.sqrt d * ((r + 3 * β * s) / (1 - 2 * β) +
      ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ + H_grad)) := by
    positivity [hreg.2.1.le]
  exact norm_trimmedMeanGD_sub_le h𝒲 hreg.1 hreg.2.1 hFc_conv hFc_smooth hη0 hηL hwc_mem hwc_min
    hw₀ S hΛ0 (fun w hw ↦ norm_trimmedMean_empGrad_sub_clusterPopGrad_le hreg 𝒟 hf_meas hf_int
      hδ hH hr hs hβ0 hβ1 CStar c' S R_good hS hRsub hRne hbad hhet n hNcov hsamp hw) T

end NetDiscretizationAndBounds

/-! ### 4. Carathéodory Measurability of Projected Gradient Iterates -/

section CaratheodoryMeasurability

private lemma aemeasurable_caratheodory_comp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℝ} (hL : 0 ≤ L)
    (G : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hG_lip : ∀ ω x y, ‖G x ω - G y ω‖ ≤ L * ‖x - y‖)
    (hG_meas : ∀ x, AEStronglyMeasurable (G x) μ)
    {φ : Ω → EuclideanSpace ℝ (Fin d)} (hφ : AEMeasurable φ μ) :
    AEMeasurable (fun ω ↦ G (φ ω) ω) μ := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
  let φ' : Ω → EuclideanSpace ℝ (Fin d) := hφ.mk φ
  have hφ'_meas : Measurable φ' := hφ.measurable_mk
  have hφ_ae : φ =ᵐ[μ] φ' := hφ.ae_eq_mk
  let G' : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ↦
    (hG_meas (u n)).aemeasurable.mk (G (u n))
  have hG'_meas : ∀ n : ℕ, Measurable (G' n) := fun n ↦ (hG_meas (u n)).aemeasurable.measurable_mk
  have hG'_ae : ∀ n : ℕ, G (u n) =ᵐ[μ] G' n := fun n ↦ (hG_meas (u n)).aemeasurable.ae_eq_mk
  have hfind_ex : ∀ (k : ℕ) (ω : Ω), ∃ n : ℕ, dist (φ' ω) (u n) < 1 / ((k : ℝ) + 1) := by
    intro k ω
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact Metric.denseRange_iff.mp hu (φ' ω) (1 / ((k : ℝ) + 1)) hpos
  let idx : ℕ → Ω → ℕ := fun k ω ↦ Nat.find (hfind_ex k ω)
  have hidx_meas : ∀ k : ℕ, Measurable (idx k) := fun k ↦ by
    refine measurable_find (hfind_ex k) fun n ↦ ?_
    have hdist_meas : Measurable (fun ω ↦ dist (φ' ω) (u n)) :=
      (continuous_id.dist continuous_const).measurable.comp hφ'_meas
    exact hdist_meas measurableSet_Iio
  let approx : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ G' (idx k ω) ω
  have happrox_meas : ∀ k : ℕ, Measurable (approx k) := fun k ↦ by
    let trunc : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun M ω ↦
      ∑ n ∈ Finset.range (M + 1), if idx k ω = n then G' n ω else 0
    have htrunc_meas : ∀ M : ℕ, Measurable (trunc M) := fun M ↦ by
      refine Finset.measurable_sum _ fun n _ ↦ ?_
      exact Measurable.ite (hidx_meas k (measurableSet_singleton n)) (hG'_meas n) measurable_const
    refine measurable_of_tendsto_metrizable htrunc_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := idx k ω) fun M hM ↦ ?_
    dsimp only [trunc]
    rw [Finset.sum_eq_single (idx k ω)]
    · simp [approx]
    · intro n _ hn
      simp [Ne.symm hn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hM)) hnot
  have hlim_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ approx k ω) atTop (𝓝 (G (φ ω) ω)) := by
    filter_upwards [hφ_ae, ae_all_iff.mpr hG'_ae] with ω hφω hGω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / (L + 1) by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hspec : dist (φ' ω) (u (idx k ω)) < 1 / ((k : ℝ) + 1) := Nat.find_spec (hfind_ex k ω)
    have happrox_eq : approx k ω = G (u (idx k ω)) ω := (hGω (idx k ω)).symm
    rw [happrox_eq, dist_eq_norm]
    have hlip := hG_lip ω (u (idx k ω)) (φ ω)
    have hdist_u : ‖u (idx k ω) - φ ω‖ < 1 / ((k : ℝ) + 1) := by
      rw [hφω, ← dist_eq_norm, dist_comm]
      exact hspec
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      gcongr
    have hε_eq : (L + 1) * (ε / (L + 1)) = ε := by
      have hpos : (0 : ℝ) < L + 1 := by linarith
      field_simp [hpos.ne']
    calc
      ‖G (u (idx k ω)) ω - G (φ ω) ω‖ ≤ L * ‖u (idx k ω) - φ ω‖ := hlip
      _ ≤ (L + 1) * ‖u (idx k ω) - φ ω‖ := by
          gcongr; linarith
      _ < (L + 1) * (1 / ((k : ℝ) + 1)) := by
          gcongr
      _ ≤ (L + 1) * (1 / ((K : ℝ) + 1)) := by
          gcongr
      _ < (L + 1) * (ε / (L + 1)) := by
          gcongr
      _ = ε := hε_eq
  exact aemeasurable_of_tendsto_metrizable_ae' (fun k ↦ (happrox_meas k).aemeasurable) hlim_ae

/-- `T`-step local projected gradient iterate `samp_i ↦ localTrainGD` (via `projGDStep`) is
`AEMeasurable` on `clientMeasure 𝒟 n i` under `IsRegularSampleLoss` and `AEStronglyMeasurable`. -/
theorem aemeasurable_localTrainGD_local {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L η : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (i : Fin m)
    (w₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    AEMeasurable
      (fun samp_i : Fin (n i) → 𝒵 ↦
        (projGDStep 𝒲 η (localEmpGrad gradF (n i) samp_i))^[T] w₀)
      (clientMeasure 𝒟 n i) := by
  have : Nonempty 𝒵 := nonempty_of_isProbabilityMeasure (𝒟 i)
  let step : (Fin (n i) → 𝒵) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun samp_i w ↦ projGDStep 𝒲 η (localEmpGrad gradF (n i) samp_i) w
  have hLip : ∀ samp_i x y, ‖step samp_i x - step samp_i y‖ ≤ (1 + |η| * L) * ‖x - y‖ := by
    intro samp_i x y
    dsimp only [step, projGDStep_def]
    have hproj := (Optimization.lipschitzWith_one_metricProj 𝒲).dist_le_mul
      (x - η • localEmpGrad gradF (n i) samp_i x)
      (y - η • localEmpGrad gradF (n i) samp_i y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj
    let dummy : (i' : Fin m) → Fin (n i') → 𝒵 := fun i' ↦
      if h : i' = i then h ▸ samp_i else fun _ ↦ Classical.arbitrary 𝒵
    have hemp_sm : ‖localEmpGrad gradF (n i) samp_i x - localEmpGrad gradF (n i) samp_i y‖ ≤
        L * ‖x - y‖ := by
      have hsm := (hasLipschitzGrad_empLoss hreg n dummy i).lipschitz x y
      have heq : ∀ u, empGrad gradF n dummy i u = localEmpGrad gradF (n i) samp_i u := fun u ↦ by
        simp [localEmpGrad_def, dummy]
      rwa [heq x, heq y] at hsm
    calc
      ‖metricProj 𝒲 (x - η • localEmpGrad gradF (n i) samp_i x) -
          metricProj 𝒲 (y - η • localEmpGrad gradF (n i) samp_i y)‖
        ≤ ‖(x - y) - η • (localEmpGrad gradF (n i) samp_i x -
            localEmpGrad gradF (n i) samp_i y)‖ := by
          convert hproj using 2; rw [smul_sub]; abel
      _ ≤ ‖x - y‖ + ‖η • (localEmpGrad gradF (n i) samp_i x -
            localEmpGrad gradF (n i) samp_i y)‖ := norm_sub_le _ _
      _ = ‖x - y‖ + |η| * ‖localEmpGrad gradF (n i) samp_i x -
            localEmpGrad gradF (n i) samp_i y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ + |η| * (L * ‖x - y‖) := by gcongr
      _ = (1 + |η| * L) * ‖x - y‖ := by ring
  have hstep_meas : ∀ w, AEStronglyMeasurable (fun samp_i ↦ step samp_i w)
      (clientMeasure 𝒟 n i) := fun w ↦ by
    have hcont_proj : Continuous (Optimization.metricProj 𝒲) :=
      (Optimization.lipschitzWith_one_metricProj 𝒲).continuous
    have hg_meas : AEStronglyMeasurable (fun samp_i ↦ localEmpGrad gradF (n i) samp_i w)
        (clientMeasure 𝒟 n i) := by
      have hj : ∀ j : Fin (n i),
          AEStronglyMeasurable (fun samp_i : Fin (n i) → 𝒵 ↦ gradF w (samp_i j))
            (clientMeasure 𝒟 n i) := fun j ↦ by
        have h1 := aestronglyMeasurable_grad_of_hasFDerivAt (hf_meas i)
          (fun u z ↦ (hreg.2.2.2.2 z).2.1 u) w
        have hmp := measurePreserving_eval (fun _ : Fin (n i) ↦ 𝒟 i) j
        rw [clientMeasure_def]
        exact h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      refine ((Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ hj j).const_smul
        (1 / (n i : ℝ))).congr (Eventually.of_forall fun samp_i ↦ ?_)
      simp [Finset.sum_apply, localEmpGrad_def]
    have hsub : AEStronglyMeasurable (fun samp_i ↦ w - η • localEmpGrad gradF (n i) samp_i w)
        (clientMeasure 𝒟 n i) :=
      aestronglyMeasurable_const.sub (hg_meas.const_smul η)
    exact hcont_proj.comp_aestronglyMeasurable hsub
  induction T with
  | zero => exact aemeasurable_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact aemeasurable_caratheodory_comp (by positivity [hreg.2.1.le])
      (fun w samp_i ↦ step samp_i w) (fun samp_i x y ↦ hLip samp_i x y) hstep_meas ih

/-- On `globalMeasure 𝒟 n`, `samp ↦ localTrainGD 𝒲 gradF n samp η T w₀` is `AEMeasurable`. -/
theorem aemeasurable_localTrainGD_of_isRegularSampleLoss {d m : ℕ} {𝒵 : Type*}
    [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L η : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    AEMeasurable (fun samp : (i : Fin m) → Fin (n i) → 𝒵 ↦
        localTrainGD 𝒲 gradF n samp η T w₀)
      (globalMeasure 𝒟 n) := by
  refine aemeasurable_pi_iff.mpr fun i ↦ ?_
  have hloc := aemeasurable_localTrainGD_local (η := η) hreg 𝒟 hf_meas n i w₀ T
  have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
  have hcomp : AEMeasurable (fun samp : (i' : Fin m) → Fin (n i') → 𝒵 ↦
      (projGDStep 𝒲 η (localEmpGrad gradF (n i) (samp i)))^[T] w₀) (globalMeasure 𝒟 n) := by
    rw [globalMeasure_def]
    exact hloc.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  refine hcomp.congr (Eventually.of_forall fun samp ↦ ?_)
  have heq_fn : localEmpGrad gradF (n i) (samp i) = empGrad gradF n samp i :=
    funext fun w ↦ (empGrad_eq_localEmpGrad gradF n samp i w).symm
  simp [localTrainGD_def, heq_fn]

end CaratheodoryMeasurability

end Papers.arxiv_2210_11538

end


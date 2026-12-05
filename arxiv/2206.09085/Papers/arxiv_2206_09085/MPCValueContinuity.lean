module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import Papers.arxiv_2206_09085.MPCDefs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Unconditional Continuity of the Ambiguity Tube MPC Value Function

This module establishes Theorem 1 (`\label{thm::existence}`) of Wu–Villanueva–Houska
(`arXiv:2206.09085`) unconditionally—without assuming monotonicity of `L` or `M` under
`AmbiguityEnclosed`:

1. **Finite-mixture approximation under ambiguity enclosure**:
   Using Arzelà–Ascoli compactness of normalized `1`-Lipschitz functions on compact metric space
   `Z` and geometric Hahn–Banach separation in finite dimension, any `p ∈ A` with
   `AmbiguityEnclosed A B` is approximated in Wasserstein-1 distance by a finite positive convex
   combination of laws in `B` (`exists_convexCombProb_dist_lt_of_ambiguityEnclosed`).
2. **Closed thickening and stability of ambiguity enclosure**:
   `closedThickening` defines the closed Hausdorff-Wasserstein `δ`-enlargement of an ambiguity
   set `B`, and `ambiguityEnclosed_closedThickening` shows via Radon–Nikodym coupling
   disintegration that if `AmbiguityEnclosed A B` and `dist A' A ≤ η` (`0 < η`, `2 * η < 1`),
   then `AmbiguityEnclosed A' (closedThickening B hδ)` with
   `δ = (1 + diam univ) * Real.sqrt (2 * η)`.
3. **Lower hemicontinuity of `mpcFeasibleSet` and continuity of `mpcValue`**:
   `lowerHemicontinuous_mpcFeasibleSet`, `isContinuousCorrespondence_mpcFeasibleSet`, and
   `continuous_mpcValue` via Berge's Maximum Theorem (`MeasureTheory.continuous_correspondenceSup`).

## Main declarations

- `Papers.«arxiv-2206.09085».exists_convexCombProb_dist_lt_of_ambiguityEnclosed`,
- `Papers.«arxiv-2206.09085».closedThickening`,
  `Papers.«arxiv-2206.09085».dist_closedThickening_le`,
  `Papers.«arxiv-2206.09085».ambiguityEnclosed_closedThickening`,
- `Papers.«arxiv-2206.09085».lowerHemicontinuous_mpcFeasibleSet`,
  `Papers.«arxiv-2206.09085».isContinuousCorrespondence_mpcFeasibleSet`,
  `Papers.«arxiv-2206.09085».continuous_mpcValue`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`):
  - Section 2.5 (`\label{sec::ambiguityMPC}`): Theorem 1 (`\label{thm::existence}`), proving
    continuity of `\mathcal{V}` via Berge's maximum theorem for arbitrary continuous `L` and `M`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_2206_09085

/-! ### 1. Compactness of `1`-Lipschitz functions and finite-mixture approximation -/

section FiniteMixtureApproximation

private theorem eval_bcf_continuous {Z : Type*} [TopologicalSpace Z] (z : Z) :
    Continuous (fun g : BoundedContinuousFunction Z ℝ ↦ g z) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun g h ↦ by
    simpa using BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := h) z).continuous

private theorem measure_finset_sum_apply {Z ι : Type*} [MeasurableSpace Z] (s : Finset ι)
    (μ : ι → Measure Z) (A : Set Z) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, add_apply, ih]

private def finsetProbSpace {Z ι : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (s : Finset ι) (w : ι → ℝ) (hw₀ : ∀ i ∈ s, 0 ≤ w i)
    (hw₁ : ∑ i ∈ s, w i = 1) (ν : ι → ProbSpace Z) : ProbSpace Z :=
  let μ : Measure Z := ∑ i ∈ s, ENNReal.ofReal (w i) • ((ν i : ProbabilityMeasure Z) : Measure Z)
  let pm : ProbabilityMeasure Z := ⟨μ, ⟨by
    simp only [μ, measure_finset_sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw₀, hw₁, ENNReal.ofReal_one]⟩⟩
  TauCeti.WassersteinSpace.mk pm (TauCeti.hasFiniteMoment_of_boundedSpace (pm : Measure Z))

private theorem toMeasure_finsetProbSpace {Z ι : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z] (s : Finset ι) (w : ι → ℝ)
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (ν : ι → ProbSpace Z) :
    ((finsetProbSpace s w hw₀ hw₁ ν : ProbabilityMeasure Z) : Measure Z) =
      ∑ i ∈ s, ENNReal.ofReal (w i) • ((ν i : ProbabilityMeasure Z) : Measure Z) :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

private theorem integral_finsetProbSpace {Z ι : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z] (s : Finset ι) (w : ι → ℝ)
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (ν : ι → ProbSpace Z)
    {φ : Z → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z ∂((finsetProbSpace s w hw₀ hw₁ ν : ProbabilityMeasure Z) : Measure Z) =
      ∑ i ∈ s, w i * ∫ z, φ z ∂((ν i : ProbabilityMeasure Z) : Measure Z) := by
  rw [toMeasure_finsetProbSpace, integral_finsetSum_measure fun i _ ↦
    (integrable_of_continuous_probSpace hφ (ν i)).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw₀ i hi)]

/-- Any probability law `p` in an ambiguity set `A` enclosed by `B` can be arbitrarily closely
approximated in Wasserstein-1 distance by a finite positive convex combination of laws in `B`. -/
theorem exists_convexCombProb_dist_lt_of_ambiguityEnclosed {Z : Type*}
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]
    {A B : AmbiguitySet Z} (hAB : AmbiguityEnclosed A B)
    {p : ProbSpace Z} (hp : p ∈ (A : Set (ProbSpace Z))) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (_ : 0 < m) (c : Fin m → ℝ) (q : Fin m → ProbSpace Z) (p₀ : ProbSpace Z),
      (∀ i, 0 < c i) ∧ (∑ i, c i = 1) ∧ (∀ i, q i ∈ (B : Set (ProbSpace Z))) ∧
      ((p₀ : ProbabilityMeasure Z) : Measure Z) =
        ∑ i, ENNReal.ofReal (c i) • ((q i : ProbabilityMeasure Z) : Measure Z) ∧
      dist p p₀ < r := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  let K : Set (BoundedContinuousFunction Z ℝ) :=
    {g : BoundedContinuousFunction Z ℝ | g z₀ = 0 ∧ LipschitzWith 1 g}
  let D : ℝ := Metric.diam (Set.univ : Set Z)
  have hK_closed : IsClosed K := by
    rw [show K = {g : BoundedContinuousFunction Z ℝ | g z₀ = 0} ∩
        ⋂ x, ⋂ y, {g : BoundedContinuousFunction Z ℝ | dist (g x) (g y) ≤ dist x y} by
      ext g; simp [K, lipschitzWith_iff_dist_le_mul]]
    exact (isClosed_eq (eval_bcf_continuous z₀) continuous_const).inter <|
      isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le ((eval_bcf_continuous x).dist (eval_bcf_continuous y)) continuous_const
  have hK_in : ∀ g : BoundedContinuousFunction Z ℝ, ∀ z : Z, g ∈ K → g z ∈ Set.Icc (-D) D :=
    fun g z ⟨hg0, hglip⟩ ↦ abs_le.1 <| by
      calc |g z| = dist (g z) (g z₀) := by rw [hg0, Real.dist_eq, sub_zero]
        _ ≤ dist z z₀ := by simpa using hglip.dist_le_mul z z₀
        _ ≤ D := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ z)
          (Set.mem_univ z₀)
  have hK_equi : Equicontinuous ((↑) : K → Z → ℝ) := fun x ↦ Metric.equicontinuousAt_iff.2
    fun ε hε ↦ ⟨ε, hε, fun y hy g ↦ by
      have h := g.2.2.dist_le_mul x y
      rw [NNReal.coe_one, one_mul, dist_comm x y] at h
      exact h.trans_lt hy⟩
  have hK_comp : IsCompact K := BoundedContinuousFunction.arzela_ascoli₂
    (Set.Icc (-D) D) isCompact_Icc K hK_closed hK_in hK_equi
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := EMetric.totallyBounded_iff'.1 hK_comp.totallyBounded
    (ENNReal.ofReal (r / 4)) (ENNReal.ofReal_pos.2 (by positivity))
  have h0K : (0 : BoundedContinuousFunction Z ℝ) ∈ K :=
    ⟨rfl, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩
  let tf : Finset (BoundedContinuousFunction Z ℝ) := ht_fin.toFinset
  have htf_ne : tf.Nonempty := by
    obtain ⟨g, hg, _⟩ := Set.mem_iUnion₂.1 (ht_cov h0K)
    exact ⟨g, (ht_fin.mem_toFinset).2 hg⟩
  let k : ℕ := Fintype.card tf
  have hk_pos : 0 < k := Fintype.card_pos_iff.2 htf_ne.to_subtype
  let ek : tf ≃ Fin k := Fintype.equivFin tf
  let g : Fin k → BoundedContinuousFunction Z ℝ := fun i ↦ (ek.symm i).1
  have hgK : ∀ i : Fin k, g i ∈ K := fun i ↦ ht_sub ((ht_fin.mem_toFinset).1 (ek.symm i).2)
  have hg_cov : ∀ f ∈ K, ∃ i : Fin k, dist f (g i) < r / 4 := fun f hf ↦ by
    obtain ⟨h, hht, hfh⟩ := Set.mem_iUnion₂.1 (ht_cov hf)
    exact ⟨ek ⟨h, (ht_fin.mem_toFinset).2 hht⟩,
      edist_lt_ofReal.1 (by simpa [g, Metric.mem_eball] using hfh)⟩
  let Φ : ProbSpace Z → EuclideanSpace ℝ (Fin k) := fun q ↦
    WithLp.toLp 2 (fun i ↦ ∫ z, g i z ∂((q : ProbabilityMeasure Z) : Measure Z))
  have hΦ_cont : Continuous Φ := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_integral_probSpace (g i).continuous)
  let S : Set (EuclideanSpace ℝ (Fin k)) := convexHull ℝ (Φ '' (B : Set (ProbSpace Z)))
  have hS_comp : IsCompact S := (B.isCompact.image hΦ_cont).convexHull
  have hpS : Φ p ∈ S := by
    by_contra hpS
    obtain ⟨ℓ, u, hS_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hS_comp.isClosed hpS
    let a : Fin k → ℝ := fun i ↦ ℓ (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
    have hℓ_eval : ∀ v : EuclideanSpace ℝ (Fin k), ℓ v = ∑ i : Fin k, v i * a i := fun v ↦ by
      have hv : v = ∑ i : Fin k, v i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, a, smul_eq_mul]
    have hℓ_int : ∀ q : ProbSpace Z,
        ℓ (Φ q) = ∫ z, (∑ i : Fin k, a i * g i z) ∂((q : ProbabilityMeasure Z) : Measure Z) :=
      fun q ↦ by
        rw [hℓ_eval (Φ q), integral_finsetSum _ fun i _ ↦
          (integrable_of_continuous_probSpace (g i).continuous q).const_mul (a i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Φ, integral_const_mul]; ring
    let C : ℝ := ∑ i : Fin k, |a i|
    have hC_pos : 0 < C := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) <| by
      intro hC0
      have ha0 : ∀ i : Fin k, a i = 0 := fun i ↦ abs_eq_zero.1 <| le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)).trans_eq
          hC0.symm) (abs_nonneg _)
      obtain ⟨q₀, hq₀⟩ := B.nonempty
      have h1 : ℓ (Φ q₀) < u := hS_lt (Φ q₀) (subset_convexHull ℝ _ ⟨q₀, hq₀, rfl⟩)
      have h0_q : ℓ (Φ q₀) = 0 := by simp [hℓ_eval, ha0]
      have h0_p : ℓ (Φ p) = 0 := by simp [hℓ_eval, ha0]
      linarith
    let φFun : Z → ℝ := fun z ↦ C⁻¹ * ∑ i : Fin k, a i * g i z
    have hφ_lip : LipschitzWith 1 φFun := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq,
        show φFun z₁ - φFun z₂ = C⁻¹ * ∑ i : Fin k, a i * (g i z₁ - g i z₂) by
          simp only [φFun, ← mul_sub, ← Finset.sum_sub_distrib],
        abs_mul, abs_of_pos (inv_pos.2 hC_pos)]
      calc C⁻¹ * |∑ i : Fin k, a i * (g i z₁ - g i z₂)|
          ≤ C⁻¹ * ∑ i : Fin k, |a i * (g i z₁ - g i z₂)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hC_pos.le)
        _ ≤ C⁻¹ * ∑ i : Fin k, |a i| * dist z₁ z₂ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, ← Real.dist_eq]
              exact mul_le_mul_of_nonneg_left
                (by simpa using (hgK i).2.dist_le_mul z₁ z₂) (abs_nonneg _))
              (inv_nonneg.2 hC_pos.le)
        _ = dist z₁ z₂ := by
            rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
    let φ : Lip1 Z := ⟨φFun, hφ_lip⟩
    have hint_eq : ∀ q : ProbSpace Z,
        ∫ z, φ.1 z ∂((q : ProbabilityMeasure Z) : Measure Z) = C⁻¹ * ℓ (Φ q) := fun q ↦ by
      simp only [φ, φFun, integral_const_mul, hℓ_int]
    obtain ⟨qₘ, hqₘ, hqₘ_eq⟩ := exists_mem_ambiguitySupport_eq B φ
    have hB_lt : ambiguitySupport B φ < C⁻¹ * u := by
      rw [← hqₘ_eq, hint_eq qₘ]
      exact mul_lt_mul_of_pos_left (hS_lt _ (subset_convexHull ℝ _ ⟨qₘ, hqₘ, rfl⟩))
        (inv_pos.2 hC_pos)
    have hA_gt : C⁻¹ * u < ambiguitySupport A φ := by
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_left hu_lt (inv_pos.2 hC_pos)) ?_
      rw [← hint_eq p]; exact integral_le_ambiguitySupport hp φ
    have hAB_le := (ambiguityEnclosed_iff_forall_lip1 A B).1 hAB φ
    linarith
  obtain ⟨ι, _, z, w, hzB, _, hw_pos, hw_sum, hz_eq⟩ := eq_pos_convex_span_of_mem_convexHull hpS
  have hι_ne : Nonempty ι := by
    by_contra h; have := not_nonempty_iff.1 h; simp at hw_sum
  let m : ℕ := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos
  let em : ι ≃ Fin m := Fintype.equivFin ι
  let c : Fin m → ℝ := fun j ↦ w (em.symm j)
  have hc_pos : ∀ j, 0 < c j := fun j ↦ hw_pos (em.symm j)
  have hc_sum : ∑ j : Fin m, c j = 1 := by
    simpa [c] using (Equiv.sum_comp em.symm w).trans hw_sum
  have hq_ex : ∀ j : Fin m, ∃ qj ∈ (B : Set (ProbSpace Z)), Φ qj = z (em.symm j) := fun j ↦
    hzB (Set.mem_range_self (em.symm j))
  choose q hqB hqΦ using hq_ex
  let p₀ : ProbSpace Z := finsetProbSpace Finset.univ c (fun j _ ↦ (hc_pos j).le) hc_sum q
  have hΦ_p₀ : Φ p₀ = Φ p := by
    ext i; simp only [Φ]; rw [integral_finsetProbSpace _ _ _ _ _ (g i).continuous]
    calc ∑ j : Fin m, c j * ∫ z, g i z ∂((q j : ProbabilityMeasure Z) : Measure Z)
        = ∑ j : Fin m, c j * (z (em.symm j)) i :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hqΦ j]
      _ = ∑ u : ι, w u * (z u) i := by
          simpa [c] using Equiv.sum_comp em.symm (fun u ↦ w u * (z u) i)
      _ = (∑ u : ι, w u • z u) i := by simp [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
      _ = (Φ p) i := by rw [hz_eq]
  have hdist_le : dist p p₀ ≤ r / 2 := by
    have : Nonempty (Lip1 Z) := nonempty_lip1 Z
    rw [dist_probSpace_eq_kantorovich]
    refine ciSup_le fun φ ↦ ?_
    let fNorm : BoundedContinuousFunction Z ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun z ↦ φ.1 z - φ.1 z₀, φ.2.continuous.sub continuous_const⟩
    have hfK : fNorm ∈ K := by
      refine ⟨sub_self (φ.1 z₀), LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
      rw [NNReal.coe_one, one_mul, Real.dist_eq, BoundedContinuousFunction.mkOfCompact_apply,
        BoundedContinuousFunction.mkOfCompact_apply]
      dsimp only [ContinuousMap.coe_mk]
      rw [sub_sub_sub_cancel_right, ← Real.dist_eq]
      simpa using φ.2.dist_le_mul z₁ z₂
    obtain ⟨i, hi⟩ := hg_cov fNorm hfK
    have hgi_eq : ∫ z, g i z ∂((p : ProbabilityMeasure Z) : Measure Z) =
        ∫ z, g i z ∂((p₀ : ProbabilityMeasure Z) : Measure Z) := by
      simpa [Φ] using (congrFun (congrArg WithLp.ofLp hΦ_p₀) i).symm
    have hint_sub : ∀ u : ProbSpace Z,
        ∫ z, (fNorm z - g i z) ∂((u : ProbabilityMeasure Z) : Measure Z) =
          ∫ z, φ.1 z ∂((u : ProbabilityMeasure Z) : Measure Z) - φ.1 z₀ -
            ∫ z, g i z ∂((u : ProbabilityMeasure Z) : Measure Z) := fun u ↦ by
      rw [integral_sub (integrable_of_continuous_probSpace fNorm.continuous u)
        (integrable_of_continuous_probSpace (g i).continuous u)]
      have hf : ∫ z, fNorm z ∂((u : ProbabilityMeasure Z) : Measure Z) =
          ∫ z, φ.1 z ∂((u : ProbabilityMeasure Z) : Measure Z) - φ.1 z₀ := by
        simpa [fNorm, integral_const] using integral_sub
          (integrable_of_continuous_probSpace φ.2.continuous u) (integrable_const (φ.1 z₀))
      rw [hf]
    have hbd_law : ∀ u : ProbSpace Z,
        |∫ z, (fNorm z - g i z) ∂((u : ProbabilityMeasure Z) : Measure Z)| ≤ r / 4 := fun u ↦ by
      have hint_bd : |∫ z, (fNorm z - g i z) ∂((u : ProbabilityMeasure Z) : Measure Z)| ≤
          ∫ z, |fNorm z - g i z| ∂((u : ProbabilityMeasure Z) : Measure Z) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := ((u : ProbabilityMeasure Z) : Measure Z)) (fun z ↦ fNorm z - g i z)
      refine hint_bd.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_const _) (ae_of_all _ fun z ↦ by
          dsimp only; rw [← Real.dist_eq]
          exact (BoundedContinuousFunction.dist_coe_le_dist z).trans hi.le)).trans_eq ?_)
      simp [integral_const]
    rw [show ∫ z, φ.1 z ∂((p : ProbabilityMeasure Z) : Measure Z) -
          ∫ z, φ.1 z ∂((p₀ : ProbabilityMeasure Z) : Measure Z) =
          ∫ z, (fNorm z - g i z) ∂((p : ProbabilityMeasure Z) : Measure Z) -
          ∫ z, (fNorm z - g i z) ∂((p₀ : ProbabilityMeasure Z) : Measure Z) by
        rw [hint_sub p, hint_sub p₀, hgi_eq]; ring]
    exact (abs_sub _ _).trans (by linarith [hbd_law p, hbd_law p₀])
  refine ⟨m, hm_pos, c, q, p₀, hc_pos, hc_sum, hqB, toMeasure_finsetProbSpace _ _ _ _ _,
    hdist_le.trans_lt (by linarith)⟩

end FiniteMixtureApproximation

/-! ### 2. Closed thickening and stability of ambiguity enclosure -/

section ClosedThickeningAndStability

/-- Closed Hausdorff–Wasserstein `δ`-thickening of an ambiguity set `B : AmbiguitySet Z`. -/
def closedThickening {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (B : AmbiguitySet Z) {δ : ℝ} (hδ : 0 ≤ δ) : AmbiguitySet Z where
  carrier := {q : ProbSpace Z | Metric.infDist q (B : Set (ProbSpace Z)) ≤ δ}
  isCompact' :=
    (isClosed_le (Metric.continuous_infDist_pt (B : Set (ProbSpace Z)))
      continuous_const).isCompact
  nonempty' := by
    obtain ⟨b, hb⟩ := B.nonempty
    exact ⟨b, by simpa [Metric.infDist_zero_of_mem hb] using hδ⟩

/-- Definitional equation for `closedThickening`. -/
theorem closedThickening_def {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (B : AmbiguitySet Z) {δ : ℝ} (hδ : 0 ≤ δ) :
    (closedThickening B hδ : Set (ProbSpace Z)) =
      {q : ProbSpace Z | Metric.infDist q (B : Set (ProbSpace Z)) ≤ δ} := by
  unfold closedThickening; rfl

/-- Membership characterization for `closedThickening`. -/
@[simp]
theorem mem_closedThickening_iff {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (B : AmbiguitySet Z) {δ : ℝ} (hδ : 0 ≤ δ) (q : ProbSpace Z) :
    q ∈ closedThickening B hδ ↔ Metric.infDist q (B : Set (ProbSpace Z)) ≤ δ := by
  unfold closedThickening; rfl

/-- An ambiguity set `B` is included in any `closedThickening B hδ`. -/
theorem subset_closedThickening {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (B : AmbiguitySet Z) {δ : ℝ} (hδ : 0 ≤ δ) :
    (B : Set (ProbSpace Z)) ⊆ (closedThickening B hδ : Set (ProbSpace Z)) := fun b hb ↦ by
  rw [SetLike.mem_coe, mem_closedThickening_iff, Metric.infDist_zero_of_mem hb]; exact hδ

/-- Every point at distance at most `δ` from some element of `B` lies in `closedThickening B hδ`. -/
theorem mem_closedThickening_of_dist_le {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {B : AmbiguitySet Z} {δ : ℝ} (hδ : 0 ≤ δ)
    {q b : ProbSpace Z} (hb : b ∈ (B : Set (ProbSpace Z))) (hdist : dist q b ≤ δ) :
    q ∈ (closedThickening B hδ : Set (ProbSpace Z)) :=
  (Metric.infDist_le_dist_of_mem hb).trans hdist

/-- Hausdorff–Wasserstein distance from `closedThickening B hδ` to `B` is at most `δ`. -/
theorem dist_closedThickening_le {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (B : AmbiguitySet Z) {δ : ℝ} (hδ : 0 ≤ δ) :
    dist (closedThickening B hδ) B ≤ δ := by
  rw [dist_ambiguitySet_eq_hausdorffDist]
  refine Metric.hausdorffDist_le_of_mem_dist hδ (fun q hq ↦ ?_)
    (fun b hb ↦ ⟨b, subset_closedThickening B hδ hb, by simp [hδ]⟩)
  obtain ⟨b, hb, hmin⟩ := exists_mem_infDist_eq_dist q B
  rw [SetLike.mem_coe, mem_closedThickening_iff] at hq
  exact ⟨b, hb, hmin ▸ hq⟩

private theorem dist_probSpace_le_diam {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (a b : ProbSpace Z) :
    dist a b ≤ Metric.diam (Set.univ : Set Z) := by
  have : Nonempty (Lip1 Z) := nonempty_lip1 Z
  rw [dist_probSpace_eq_kantorovich]
  refine ciSup_le fun φ ↦ ?_
  have hpt : ∀ x y : Z, φ.1 x ≤ φ.1 y + Metric.diam (Set.univ : Set Z) := fun x y ↦ by
    have h1 : φ.1 x - φ.1 y ≤ dist x y :=
      (le_abs_self _).trans (by simpa [Real.dist_eq] using φ.2.dist_le_mul x y)
    linarith [Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x)
      (Set.mem_univ y)]
  have hdir : ∀ u v : ProbSpace Z,
      ∫ x, φ.1 x ∂((u : ProbabilityMeasure Z) : Measure Z) -
        ∫ y, φ.1 y ∂((v : ProbabilityMeasure Z) : Measure Z) ≤
        Metric.diam (Set.univ : Set Z) := fun u v ↦ by
    have hx : ∀ x : Z, φ.1 x ≤
        (∫ y, φ.1 y ∂((v : ProbabilityMeasure Z) : Measure Z)) +
          Metric.diam (Set.univ : Set Z) := fun x ↦ by
      have hle := integral_mono (integrable_const (φ.1 x))
        ((integrable_of_continuous_probSpace φ.2.continuous v).add (integrable_const _))
        (fun y ↦ hpt x y)
      simpa [integral_const, integral_add (integrable_of_continuous_probSpace φ.2.continuous v)
        (integrable_const _)] using hle
    have hle := integral_mono (integrable_of_continuous_probSpace φ.2.continuous u)
      (integrable_const _) hx
    simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul] at hle
    linarith
  exact abs_le.2 ⟨by linarith [hdir b a], hdir a b⟩

/-- Stability of ambiguity enclosure under Hausdorff–Wasserstein perturbations: if `A ⪯ B` and
`dist A' A ≤ η` with `0 < η` and `2 * η < 1`, then `A'` is enclosed by the closed thickening of
`B` of radius `(1 + diam univ) * √(2 * η)`. -/
theorem ambiguityEnclosed_closedThickening {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {A A' B : AmbiguitySet Z} (hAB : AmbiguityEnclosed A B)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : 2 * η < 1) (hdist : dist A' A ≤ η) :
    AmbiguityEnclosed A' (closedThickening B
      (mul_nonneg (add_nonneg zero_le_one (@Metric.diam_nonneg Z Set.univ _))
        (Real.sqrt_nonneg (2 * η)))) := by
  classical
  let D : ℝ := Metric.diam (Set.univ : Set Z)
  let δ : ℝ := (1 + D) * Real.sqrt (2 * η)
  have hδ : 0 ≤ δ := mul_nonneg (add_nonneg zero_le_one Metric.diam_nonneg) (Real.sqrt_nonneg _)
  rw [ambiguityEnclosed_iff_forall_lip1]; intro φ; rw [ambiguitySupport_le_iff]; intro p' hp'
  have : Nonempty Z :=
    MeasureTheory.nonempty_of_isProbabilityMeasure ((p' : ProbabilityMeasure Z) : Measure Z)
  obtain ⟨p, hp, hp_min⟩ := exists_mem_infDist_eq_dist p' A
  have hp_dist : dist p' p ≤ η := by
    rw [← hp_min]
    exact (Metric.infDist_le_hausdorffDist_of_mem hp' (edist_ne_top A' A)).trans
      ((dist_ambiguitySet_eq_hausdorffDist A' A).symm.trans_le hdist)
  obtain ⟨m, hm_pos, c, q, p₀, hc_pos, hc_sum, hqB, hp₀_meas, hp₀_dist⟩ :=
    exists_convexCombProb_dist_lt_of_ambiguityEnclosed hAB hp hη_pos
  have hp'p0 : dist p₀ p' < 2 * η := by
    rw [dist_comm p₀ p']
    linarith [dist_triangle p' p p₀]
  let μ₀ : Measure Z := ((p₀ : ProbabilityMeasure Z) : Measure Z)
  let μ' : Measure Z := ((p' : ProbabilityMeasure Z) : Measure Z)
  let ν : Fin m → Measure Z := fun i ↦ ((q i : ProbabilityMeasure Z) : Measure Z)
  have hW_lt : TauCeti.wassersteinEDist 1 μ₀ μ' < ENNReal.ofReal (2 * η) := by
    rw [← TauCeti.WassersteinSpace.edist_def p₀ p', edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hp'p0
  obtain ⟨π, hπ, hπ_lp⟩ := TauCeti.wassersteinEDist_lt_iff.1 hW_lt
  have hπ_lin : ∫⁻ z : Z × Z, edist z.1 z.2 ∂π < ENNReal.ofReal (2 * η) := by
    rwa [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hπ_lp
  have hα_ne0 : ∀ i : Fin m, ENNReal.ofReal (c i) ≠ 0 := fun i ↦
    (ENNReal.ofReal_pos.2 (hc_pos i)).ne'
  have hα_ne_top : ∀ i : Fin m, ENNReal.ofReal (c i) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have hle_sum : ∀ i : Fin m, ENNReal.ofReal (c i) • ν i ≤ μ₀ := fun i ↦ by
    dsimp only [μ₀, ν]; rw [hp₀_meas, Measure.le_iff']; intro s; rw [measure_finset_sum_apply]
    exact Finset.single_le_sum (f := fun j ↦ (ENNReal.ofReal (c j) • ν j) s)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  let r : Fin m → Z → ℝ≥0∞ := fun i ↦ (ENNReal.ofReal (c i) • ν i).rnDeriv μ₀
  have hr_meas : ∀ i : Fin m, Measurable (r i) := fun i ↦ Measure.measurable_rnDeriv _ _
  have hr_wd : ∀ i : Fin m, μ₀.withDensity (r i) = ENNReal.ofReal (c i) • ν i := fun i ↦
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hle_sum i))
  have hsum_wd : μ₀.withDensity (fun x ↦ ∑ i : Fin m, r i x) = μ₀ := by
    have hadd : ∀ s : Finset (Fin m),
        μ₀.withDensity (fun x ↦ ∑ i ∈ s, r i x) = ∑ i ∈ s, μ₀.withDensity (r i) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        change μ₀.withDensity (r i + fun x ↦ ∑ j ∈ s, r j x) = _
        rw [withDensity_add_left (hr_meas i), ih]
    rw [hadd Finset.univ]; simp_rw [hr_wd]; exact hp₀_meas.symm
  have hsum_ae1 : (fun x ↦ ∑ i : Fin m, r i x) =ᵐ[μ₀] 1 := by
    have h1 := Measure.rnDeriv_withDensity μ₀
      (Finset.measurable_sum Finset.univ fun i _ ↦ hr_meas i)
    rw [hsum_wd] at h1
    exact h1.symm.trans (Measure.rnDeriv_self μ₀)
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let S : Set Z := {x : Z | ∑ i : Fin m, r i x = 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton 1).preimage
      (Finset.measurable_sum Finset.univ fun i _ ↦ hr_meas i)
  let w : Fin m → Z → ℝ≥0∞ := fun i x ↦ if x ∈ S then r i x else if i = i₀ then 1 else 0
  have hw_meas : ∀ i : Fin m, Measurable (w i) := fun i ↦
    Measurable.ite hS_meas (hr_meas i) measurable_const
  have hw_sum : ∀ x : Z, ∑ i : Fin m, w i x = 1 := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [w, hx, ↓reduceIte]; exact hx
    · simp only [w, hx, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  have hw_wd : ∀ i : Fin m, μ₀.withDensity (w i) = ENNReal.ofReal (c i) • ν i := fun i ↦ by
    refine (withDensity_congr_ae ?_).trans (hr_wd i)
    filter_upwards [hsum_ae1] with x hx
    have hxS : x ∈ S := hx
    simp [w, hxS]
  let πSub : Fin m → Measure (Z × Z) := fun i ↦
    π.withDensity (fun z ↦ (ENNReal.ofReal (c i))⁻¹ * w i z.1)
  have hπSub_fst : ∀ i : Fin m, (πSub i).fst = ν i := fun i ↦ by
    ext A hA
    rw [Measure.fst_apply hA, withDensity_apply _ (hA.preimage measurable_fst)]
    have hcomp : ∫⁻ z in Prod.fst ⁻¹' A, (ENNReal.ofReal (c i))⁻¹ * w i z.1 ∂π =
        ∫⁻ x, A.indicator (fun x ↦ (ENNReal.ofReal (c i))⁻¹ * w i x) x ∂μ₀ := by
      have hf : Measurable (fun x ↦ (ENNReal.ofReal (c i))⁻¹ * w i x) :=
        (hw_meas i).const_mul _
      rw [← lintegral_indicator (hA.preimage measurable_fst),
        ← hπ.lintegral_comp_fst (hf.indicator hA).aemeasurable]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z.1 ∈ A <;> simp [hz]
    have hsm : μ₀.withDensity (fun x ↦ (ENNReal.ofReal (c i))⁻¹ * w i x) =
        (ENNReal.ofReal (c i))⁻¹ • μ₀.withDensity (w i) :=
      withDensity_smul (ENNReal.ofReal (c i))⁻¹ (hw_meas i)
    rw [hcomp, lintegral_indicator hA, ← withDensity_apply _ hA, hsm, hw_wd i, smul_smul,
      ENNReal.inv_mul_cancel (hα_ne0 i) (hα_ne_top i), one_smul]
  have hπSub_prob : ∀ i : Fin m, IsProbabilityMeasure (πSub i) := fun i ↦ ⟨by
    rw [← Measure.fst_univ, hπSub_fst i, measure_univ]⟩
  let qTilde : Fin m → ProbSpace Z := fun i ↦
    let pm : ProbabilityMeasure Z := ⟨(πSub i).snd, by have := hπSub_prob i; infer_instance⟩
    TauCeti.WassersteinSpace.mk pm (TauCeti.hasFiniteMoment_of_boundedSpace (pm : Measure Z))
  have hqTilde_meas : ∀ i : Fin m,
      ((qTilde i : ProbabilityMeasure Z) : Measure Z) = (πSub i).snd := fun i ↦
    (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
      (ProbabilityMeasure.coe_mk _ _)
  have hw1 : ∀ i : Fin m, Measurable (fun z : Z × Z ↦ w i z.1) := fun i ↦
    (hw_meas i).comp measurable_fst
  have hμ'_sum : μ' = ∑ i : Fin m, ENNReal.ofReal (c i) • (πSub i).snd := by
    ext A hA
    rw [measure_finset_sum_apply]
    have hterm : ∀ i : Fin m,
        (ENNReal.ofReal (c i) • (πSub i).snd) A = ∫⁻ z in Prod.snd ⁻¹' A, w i z.1 ∂π :=
      fun i ↦ by
        rw [smul_apply, smul_eq_mul, Measure.snd_apply hA,
          withDensity_apply _ (hA.preimage measurable_snd),
          ← lintegral_const_mul _ ((hw1 i).const_mul _)]
        exact setLIntegral_congr_fun (hA.preimage measurable_snd) fun z _ ↦ by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (hα_ne0 i) (hα_ne_top i), one_mul]
    simp_rw [hterm]
    rw [← lintegral_finsetSum Finset.univ fun i _ ↦ hw1 i]
    have h1 : (fun z : Z × Z ↦ ∑ i : Fin m, w i z.1) = fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun z ↦ hw_sum z.1
    simp only [h1, setLIntegral_one]
    rw [← Measure.snd_apply hA, hπ.snd_eq]
  have hsum_edist : ∑ i : Fin m, ENNReal.ofReal (c i) * edist (q i) (qTilde i) ≤
      ∫⁻ z : Z × Z, edist z.1 z.2 ∂π := by
    have hstep : ∀ i : Fin m, ENNReal.ofReal (c i) * edist (q i) (qTilde i) ≤
        ∫⁻ z : Z × Z, w i z.1 * edist z.1 z.2 ∂π := fun i ↦ by
      have hW := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 1) measurable_edist
        one_ne_zero ENNReal.one_ne_top ⟨hπSub_fst i, (hqTilde_meas i).symm⟩
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hW
      rw [← TauCeti.WassersteinSpace.edist_def (q i) (qTilde i),
        lintegral_withDensity_eq_lintegral_mul π ((hw1 i).const_mul _) measurable_edist] at hW
      have hm1 : Measurable (fun z : Z × Z ↦
          ((ENNReal.ofReal (c i))⁻¹ * w i z.1) * edist z.1 z.2) :=
        ((hw1 i).const_mul _).mul measurable_edist
      calc ENNReal.ofReal (c i) * edist (q i) (qTilde i)
          ≤ ENNReal.ofReal (c i) * ∫⁻ z : Z × Z,
              ((ENNReal.ofReal (c i))⁻¹ * w i z.1) * edist z.1 z.2 ∂π := mul_le_mul_right hW _
        _ = ∫⁻ z : Z × Z, ENNReal.ofReal (c i) *
              (((ENNReal.ofReal (c i))⁻¹ * w i z.1) * edist z.1 z.2) ∂π := by
            rw [← lintegral_const_mul _ hm1]
        _ = ∫⁻ z : Z × Z, w i z.1 * edist z.1 z.2 ∂π := lintegral_congr fun z ↦ by
            rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (hα_ne0 i) (hα_ne_top i),
              one_mul]
    have hm2 : ∀ i : Fin m, Measurable (fun z : Z × Z ↦ w i z.1 * edist z.1 z.2) := fun i ↦
      (hw1 i).mul measurable_edist
    calc ∑ i : Fin m, ENNReal.ofReal (c i) * edist (q i) (qTilde i)
        ≤ ∑ i : Fin m, ∫⁻ z : Z × Z, w i z.1 * edist z.1 z.2 ∂π :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = ∫⁻ z : Z × Z, ∑ i : Fin m, w i z.1 * edist z.1 z.2 ∂π := by
          rw [← lintegral_finsetSum Finset.univ fun i _ ↦ hm2 i]
      _ = ∫⁻ z : Z × Z, edist z.1 z.2 ∂π := lintegral_congr fun z ↦ by
          rw [← Finset.sum_mul, hw_sum z.1, one_mul]
  have hsum_dist : ∑ i : Fin m, c i * dist (q i) (qTilde i) < 2 * η := by
    have hlt := hsum_edist.trans_lt hπ_lin
    have hof : ENNReal.ofReal (∑ i : Fin m, c i * dist (q i) (qTilde i)) =
        ∑ i : Fin m, ENNReal.ofReal (c i) * edist (q i) (qTilde i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hc_pos i).le dist_nonneg]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_mul (hc_pos i).le, edist_dist]
    rw [← hof] at hlt; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt
  let bad : Finset (Fin m) := Finset.univ.filter fun i ↦ Real.sqrt (2 * η) ≤ dist (q i) (qTilde i)
  let good : Finset (Fin m) := Finset.univ.filter fun i ↦ dist (q i) (qTilde i) < Real.sqrt (2 * η)
  have hdisj : Disjoint bad good := Finset.disjoint_filter.2 fun i _ h1 h2 ↦ not_le.2 h2 h1
  have hunion : bad ∪ good = Finset.univ := by
    ext i; simp only [bad, good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt _ _⟩
  let α : ℝ := ∑ i ∈ bad, c i
  have hα_nonneg : 0 ≤ α := Finset.sum_nonneg fun i _ ↦ (hc_pos i).le
  have hsqrt_pos : 0 < Real.sqrt (2 * η) := Real.sqrt_pos.2 (by positivity)
  have hα_lt_sqrt : α < Real.sqrt (2 * η) := by
    have h1 : Real.sqrt (2 * η) * α ≤ ∑ i ∈ bad, c i * dist (q i) (qTilde i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hi).2 (hc_pos i).le
    have h2 := Finset.sum_le_univ_sum_of_nonneg (s := bad) fun i ↦
      mul_nonneg (hc_pos i).le (dist_nonneg (x := q i) (y := qTilde i))
    have h3 : Real.sqrt (2 * η) * α < Real.sqrt (2 * η) * Real.sqrt (2 * η) :=
      ((h1.trans h2).trans_lt hsum_dist).trans_eq (Real.mul_self_sqrt (by positivity)).symm
    exact lt_of_mul_lt_mul_left h3 hsqrt_pos.le
  have h1α_pos : 0 < 1 - α := sub_pos.2 (hα_lt_sqrt.trans (Real.sqrt_lt' one_pos |>.2
    (by norm_num; exact hη_lt)))
  have hgood_sum : ∑ i ∈ good, c i = 1 - α := by
    have hsum_split : ∑ i ∈ bad, c i + ∑ i ∈ good, c i = ∑ i : Fin m, c i := by
      rw [← Finset.sum_union hdisj, hunion]
    linarith [hc_sum]
  let rBad : ProbSpace Z := if hα : 0 < α then
      finsetProbSpace bad (fun i ↦ c i / α) (fun i _ ↦ div_nonneg (hc_pos i).le hα.le)
        (by rw [← Finset.sum_div, div_self hα.ne']) qTilde
    else p₀
  have hbad_int : α * ∫ z, φ.1 z ∂((rBad : ProbabilityMeasure Z) : Measure Z) =
      ∑ i ∈ bad, c i * ∫ z, φ.1 z ∂((qTilde i : ProbabilityMeasure Z) : Measure Z) := by
    dsimp only [rBad]; split_ifs with hα
    · rw [integral_finsetProbSpace _ _ _ _ _ φ.2.continuous, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hα.ne']
    · have hα0 : α = 0 := le_antisymm (not_lt.1 hα) hα_nonneg
      have hbad0 : bad = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ by
        linarith [Finset.single_le_sum (fun j _ ↦ (hc_pos j).le) hi, hc_pos i]
      simp [hα0, hbad0]
  let q' : Fin m → ProbSpace Z := fun i ↦
    convexCombProb (1 - α) h1α_pos.le (sub_le_self 1 hα_nonneg) (qTilde i) rBad
  have hq'_mem : ∀ i ∈ good, q' i ∈ (closedThickening B hδ : Set (ProbSpace Z)) := fun i hi ↦ by
    refine mem_closedThickening_of_dist_le hδ (hqB i) ?_
    have hcc := dist_convexCombProb_le (1 - α) h1α_pos.le (sub_le_self 1 hα_nonneg)
      (qTilde i) (qTilde i) rBad (qTilde i)
    rw [convexCombProb_self, dist_self, mul_zero, zero_add, sub_sub_cancel] at hcc
    have h1 := hcc.trans (mul_le_mul_of_nonneg_left (dist_probSpace_le_diam rBad (qTilde i))
      hα_nonneg)
    have h2 : dist (qTilde i) (q i) < Real.sqrt (2 * η) := by
      rw [dist_comm]; exact (Finset.mem_filter.1 hi).2
    have h3 : α * D ≤ Real.sqrt (2 * η) * D :=
      mul_le_mul_of_nonneg_right hα_lt_sqrt.le Metric.diam_nonneg
    dsimp only [δ]; linarith [dist_triangle (q' i) (qTilde i) (q i)]
  have hq'_int : ∀ i : Fin m,
      ∫ z, φ.1 z ∂((q' i : ProbabilityMeasure Z) : Measure Z) =
        (1 - α) * ∫ z, φ.1 z ∂((qTilde i : ProbabilityMeasure Z) : Measure Z) +
          α * ∫ z, φ.1 z ∂((rBad : ProbabilityMeasure Z) : Measure Z) := fun i ↦ by
    have h := integral_convexCombProb (1 - α) h1α_pos.le (sub_le_self 1 hα_nonneg)
      (qTilde i) rBad (integrable_of_continuous_probSpace φ.2.continuous (qTilde i))
      (integrable_of_continuous_probSpace φ.2.continuous rBad)
    rwa [sub_sub_cancel] at h
  have hsum_μ' : ∫ z, φ.1 z ∂μ' =
      ∑ i : Fin m, c i * ∫ z, φ.1 z ∂((qTilde i : ProbabilityMeasure Z) : Measure Z) := by
    rw [hμ'_sum, integral_finsetSum_measure fun i _ ↦ (Integrable.smul_measure
      (by rw [← hqTilde_meas i]; exact integrable_of_continuous_probSpace φ.2.continuous _)
      (hα_ne_top i))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hc_pos i).le,
        ← hqTilde_meas i]
  calc ∫ z, φ.1 z ∂((p' : ProbabilityMeasure Z) : Measure Z)
      = ∑ i ∈ bad, c i * ∫ z, φ.1 z ∂((qTilde i : ProbabilityMeasure Z) : Measure Z) +
          ∑ i ∈ good, c i * ∫ z, φ.1 z ∂((qTilde i : ProbabilityMeasure Z) : Measure Z) := by
        rw [show ((p' : ProbabilityMeasure Z) : Measure Z) = μ' from rfl, hsum_μ', ← hunion,
          Finset.sum_union hdisj]
    _ = (∑ i ∈ good, c i / (1 - α)) *
            (α * ∫ z, φ.1 z ∂((rBad : ProbabilityMeasure Z) : Measure Z)) +
          ∑ i ∈ good, (c i / (1 - α)) *
            ((1 - α) * ∫ z, φ.1 z ∂((qTilde i : ProbabilityMeasure Z) : Measure Z)) := by
        rw [hbad_int, ← Finset.sum_div, hgood_sum, div_self h1α_pos.ne', one_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, div_mul_cancel₀ _ h1α_pos.ne']
    _ = ∑ i ∈ good, (c i / (1 - α)) *
            ∫ z, φ.1 z ∂((q' i : ProbabilityMeasure Z) : Measure Z) := by
        rw [Finset.sum_mul, add_comm, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hq'_int i]; ring
    _ ≤ ∑ i ∈ good, (c i / (1 - α)) * ambiguitySupport (closedThickening B hδ) φ :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (integral_le_ambiguitySupport (hq'_mem i hi) φ) (div_nonneg (hc_pos i).le h1α_pos.le)
    _ = ambiguitySupport (closedThickening B hδ) φ := by
        rw [← Finset.sum_mul, ← Finset.sum_div, hgood_sum, div_self h1α_pos.ne', one_mul]

end ClosedThickeningAndStability

/-! ### 3. Lower hemicontinuity of `mpcFeasibleSet` and unconditional `continuous_mpcValue` -/

section UnconditionalValueContinuity

private def tubeRadiusSeq (D K : ℝ) : ℕ → ℝ → ℝ
  | 0, r => r
  | k + 1, r => (1 + D) * Real.sqrt (2 * (K * tubeRadiusSeq D K k r))

private theorem tubeRadiusSeq_pos {D K r : ℝ} (hD : 0 ≤ D) (hK : 0 < K) (hr : 0 < r) :
    ∀ k : ℕ, 0 < tubeRadiusSeq D K k r
  | 0 => hr
  | k + 1 => mul_pos (by linarith) (Real.sqrt_pos.2 (by
      have := tubeRadiusSeq_pos hD hK hr k; positivity))

private theorem continuous_tubeRadiusSeq (D K : ℝ) : ∀ k : ℕ, Continuous (tubeRadiusSeq D K k)
  | 0 => continuous_id
  | k + 1 => continuous_const.mul
      ((continuous_const.mul (continuous_const.mul (continuous_tubeRadiusSeq D K k))).sqrt)

private theorem tubeRadiusSeq_apply_zero (D K : ℝ) : ∀ k : ℕ, tubeRadiusSeq D K k 0 = 0
  | 0 => rfl
  | k + 1 => by simp [tubeRadiusSeq, tubeRadiusSeq_apply_zero D K k]

private theorem exists_tubeRadiusSeq_lt {D K ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ r₀ > 0, ∀ k : ℕ, k ≤ N →
      2 * (K * tubeRadiusSeq D K k r₀) < 1 ∧ tubeRadiusSeq D K k r₀ < ε := by
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k ∈ Finset.range (N + 1),
      2 * (K * tubeRadiusSeq D K k r) < 1 ∧ tubeRadiusSeq D K k r < ε := by
    rw [Filter.eventually_all_finset]; intro k _
    have htend : Tendsto (tubeRadiusSeq D K k) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [tubeRadiusSeq_apply_zero D K k] using (continuous_tubeRadiusSeq D K k).tendsto 0
    have htend2 : Tendsto (fun r ↦ 2 * (K * tubeRadiusSeq D K k r)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul htend))
    exact (htend2.eventually (Iio_mem_nhds zero_lt_one)).and (htend.eventually (Iio_mem_nhds hε))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ₀ / 2, half_pos hδ₀, fun k hk ↦ hball (y := δ₀ / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀)]; exact half_lt_self hδ₀)
    k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))⟩

/-- Unconditional lower hemicontinuity of `mpcFeasibleSet` on `↥X`. -/
theorem lowerHemicontinuous_mpcFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) :
    LowerHemicontinuous (mpcFeasibleSet f hf ℱ Ω N) := by
  classical
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  rw [lowerHemicontinuous_iff]; intro y₀; rw [lowerHemicontinuousAt_iff]
  rintro O hO ⟨⟨P, μ⟩, hfeas, hOmem⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (P, μ) hOmem
  let D : ℝ := Metric.diam (Set.univ : Set ↥X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  let K : ℝ := (transitionPhiLipConst K_f ℱ : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀_bd⟩ := exists_tubeRadiusSeq_lt (D := D) (K := K) hε N
  filter_upwards [Metric.ball_mem_nhds y₀ hr₀_pos] with y' hy'
  have hy'_dist : dist y' y₀ < r₀ := Metric.mem_ball.1 hy'
  let P' : Fin (N + 1) → AmbiguitySet ↥X := fun k ↦
    if k.1 = 0 then P 0 ⊔ diracAmbiguity y'
    else closedThickening (P k) (tubeRadiusSeq_pos hD hK_pos hr₀_pos k.1).le
  have hP'_dist : ∀ k : Fin (N + 1), dist (P' k) (P k) ≤ tubeRadiusSeq D K k.1 r₀ := fun k ↦ by
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      simp only [P', Fin.val_zero, ↓reduceIte, tubeRadiusSeq]
      rw [dist_ambiguitySet_eq_hausdorffDist]
      refine Metric.hausdorffDist_le_of_mem_dist hr₀_pos.le (fun p hp ↦ ?_) fun p hp ↦
        ⟨p, by rw [TopologicalSpace.NonemptyCompacts.coe_sup]; exact Set.mem_union_left _ hp,
          by simp [hr₀_pos.le]⟩
      rw [TopologicalSpace.NonemptyCompacts.coe_sup, Set.mem_union, coe_diracAmbiguity,
        Set.mem_singleton_iff] at hp
      rcases hp with hpP | rfl
      · exact ⟨p, hpP, by simp [hr₀_pos.le]⟩
      · exact ⟨diracProb y₀, ((mem_mpcFeasibleSet_iff f hf ℱ Ω N y₀ (P, μ)).1 hfeas).1,
          by rw [dist_diracProb]; exact hy'_dist.le⟩
    · simp only [P', hk0, ↓reduceIte]; exact dist_closedThickening_le (P k) _
  have hfeas' : (P', μ) ∈ mpcFeasibleSet f hf ℱ Ω N y' := by
    rw [mem_mpcFeasibleSet_iff]
    refine ⟨?_, fun k ↦ ?_⟩
    · simp only [P', Fin.val_zero, ↓reduceIte, TopologicalSpace.NonemptyCompacts.coe_sup,
        coe_diracAmbiguity]
      exact Set.mem_union_right _ (Set.mem_singleton _)
    · obtain ⟨hη_lt, _⟩ := hr₀_bd k.1 k.isLt.le
      have hη_pos : 0 < K * tubeRadiusSeq D K k.1 r₀ :=
        mul_pos hK_pos (tubeRadiusSeq_pos hD hK_pos hr₀_pos k.1)
      have hF_dist : dist (ambiguityTransition f hf Ω (P' k.castSucc) (μ k).1)
          (ambiguityTransition f hf Ω (P k.castSucc) (μ k).1) ≤ K * tubeRadiusSeq D K k.1 r₀ := by
        have hlip := (lipschitzWith_ambiguityTransition hf ℱ Ω).dist_le_mul
          (WithLp.toLp 1 (P' k.castSucc, μ k)) (WithLp.toLp 1 (P k.castSucc, μ k))
        rw [dist_toLp_one_prod, dist_self, add_zero] at hlip
        have hC_le : (transitionPhiLipConst K_f ℱ : ℝ) ≤ K := by dsimp [K]; linarith
        have hpk := hP'_dist k.castSucc; rw [Fin.val_castSucc] at hpk
        exact hlip.trans ((mul_le_mul_of_nonneg_right hC_le dist_nonneg).trans
          (mul_le_mul_of_nonneg_left hpk hK_pos.le))
      have hAB := ((mem_mpcFeasibleSet_iff f hf ℱ Ω N y₀ (P, μ)).1 hfeas).2 k
      have hstab := ambiguityEnclosed_closedThickening hAB hη_pos hη_lt hF_dist
      have hP'succ : P' k.succ = closedThickening (P k.succ)
          (mul_nonneg (add_nonneg zero_le_one (@Metric.diam_nonneg ↥X Set.univ _))
            (Real.sqrt_nonneg (2 * (K * tubeRadiusSeq D K k.1 r₀)))) := by
        have hsucc_ne : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
        simp only [P', hsucc_ne, ↓reduceIte]; congr 1
      dsimp only at hstab ⊢; rwa [hP'succ]
  have hdist_lt : dist (P', μ) (P, μ) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff hε).2 fun k ↦
      (hP'_dist k).trans_lt (hr₀_bd k.1 (Nat.le_of_lt_succ k.isLt)).2, by simp [hε]⟩
  exact ⟨(P', μ), hfeas', hball hdist_lt⟩

/-- `mpcFeasibleSet` is a continuous correspondence on `↥X` in the sense of Berge's theorem. -/
theorem isContinuousCorrespondence_mpcFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) :
    MeasureTheory.IsContinuousCorrespondence (mpcFeasibleSet f hf ℱ Ω N) :=
  ⟨mpcFeasibleSet_nonempty f hf ℱ Ω N,
   isCompact_mpcFeasibleSet hf ℱ Ω N,
   upperHemicontinuous_mpcFeasibleSet hf ℱ Ω N,
   lowerHemicontinuous_mpcFeasibleSet hf ℱ Ω N⟩

/-- Unconditional continuity of the MPC value function `mpcValue` on `↥X` for any continuous stage
and terminal costs `L` and `M`, via Berge's Maximum Theorem. -/
theorem continuous_mpcValue {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) :
    Continuous (mpcValue f hf ℱ Ω N L M) := by
  let Γ := mpcFeasibleSet f hf ℱ Ω N
  let F : ↥X → MPCDecision X U ℱ N → ℝ := fun _ z ↦ -mpcObjective L M z
  have hΓ := isContinuousCorrespondence_mpcFeasibleSet hf ℱ Ω N
  have hF : Continuous (Function.uncurry F) :=
    ((continuous_mpcObjective hL hM).comp continuous_snd).neg
  have heq : mpcValue f hf ℱ Ω N L M = fun y ↦ -MeasureTheory.correspondenceSup Γ F y := by
    ext y
    rw [mpcValue_def, MeasureTheory.correspondenceSup_apply,
      show F y '' Γ y = -(mpcObjective L M '' Γ y) by
        ext r; simp only [F, Set.mem_image, Set.mem_neg, neg_eq_iff_eq_neg],
      Real.sSup_neg, neg_neg]
  rw [heq]
  exact (MeasureTheory.continuous_correspondenceSup hΓ hF).neg

end UnconditionalValueContinuity

end Papers.arxiv_2206_09085

end

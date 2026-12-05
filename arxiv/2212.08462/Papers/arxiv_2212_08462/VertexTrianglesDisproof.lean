module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.TrianglesAsymptotics

import PaperLib.Probability.Distributions.ParetoProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-Vertex Triangles Case-2 Disproof and Standing Non-Vacuity

This module formalizes the Case-2 disproof of the single-vertex triangle concentration claim in
Theorem 2(iv) of Avena, Garlaschelli, Hazra, and Lalli (`arXiv:2212.08462` v3) for
$\mathbf{G}_n(\alpha, \varepsilon)$ (`0 < α < 1`), together with an explicit non-vacuity witness:

1. **`theorem2_iv_vertexTriangles_tendsto_zero`**: for every $\alpha \in (0, 1)$, every vertex
   selector `i`, and every $\delta > 0$, $12 \Delta_n(i) / (\alpha^3 \sqrt{n}) \to^{\mathbb{P}} 0$
   at the critical scaling $\varepsilon_n = n^{-1/\alpha}$ (proved by truncating $W_i \le M$ and
   applying Markov's inequality with `integral_pareto_one_sub_exp_le`).
2. **`theorem2_iv_vertexTriangles_div_expect_tendsto_zero`**: combining
   `theorem2_iv_vertexTriangles_tendsto_zero` with `theorem2_iii_critical` ($\mathbf{E}[\Delta_n(i)]
   \sim -(\alpha^3 / 12)\Gamma(-\alpha / 2)^3 \sqrt{n} > 0$) proves
   $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \to^{\mathbb{P}} 0$.
3. **`theorem2_iv_vertexTriangles_not_tendsto` and `theorem2_iv_vertexTriangles_false`**: standard
   Lean axioms disproof showing the literal `v3` claim
   $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \to^{\mathbb{P}} 1$ is false.
4. **`triangles_wedges_standing_nonvacuous`**: explicit witness at $\alpha = 1 / 2$ inhabiting all
   standing parameters, asymptotic constants, and strict positivity of both $\mathbf{E}[\Delta_3]$
   and $\mathbf{E}[\Delta_3(0)]$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `RevisedversionOct2024.tex`: Theorem 2(iv) second claim
  (L391–393, Section 5 L1160).

## Formalization notes

- **Theorem 2(iv) vertex triangles (`RevisedversionOct2024.tex:391-393`, Section 5 `L1160`) — Case 2
  (irreparably false)**: the `v3` claim $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \to^{\mathbb{P}} 1$
  at $\varepsilon_n = n^{-1 / \alpha}$ is false because
  $12 \Delta_n(i) / (\alpha^3 \sqrt{n}) \to^{\mathbb{P}} 0$
  (`theorem2_iv_vertexTriangles_tendsto_zero`) while
  $\mathbf{E}[\Delta_n(i)] \sim -(\alpha^3 / 12)\Gamma(-\alpha / 2)^3 \sqrt{n} > 0$
  (`theorem2_iii_critical`), yielding
  $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \to^{\mathbb{P}} 0 \ne 1$
  (`theorem2_iv_vertexTriangles_div_expect_tendsto_zero`).
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Asymptotics Set
open scoped Topology Finset ENNReal NNReal Asymptotics

/-! ### 1. Conditional Tail Bounds and Single-Vertex Disproof -/

private lemma integrable_condGraph {n : ℕ} (ε : ℝ) (w : Fin n → ℝ)
    (f : SimpleGraph (Fin n) → ℝ) : Integrable f (condGraphMeasure n ε w) :=
  Integrable.of_bound (measurable_simpleGraph_fun _).aestronglyMeasurable
    (∑ G : SimpleGraph (Fin n), ‖f G‖)
    (ae_of_all _ fun G ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ G))

private lemma integrable_condGraph_real {n : ℕ} {α : ℝ} (hα : 0 < α) (ε : ℝ)
    (s : Set (SimpleGraph (Fin n))) :
    Integrable (fun w ↦ (condGraphMeasure n ε w).real s) (paretoWeightMeasure n α) := by
  have : IsProbabilityMeasure (paretoWeightMeasure n α) :=
    isProbabilityMeasure_paretoWeightMeasure n hα
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ ↦ ?_)
  · have hmeas : Measurable fun w : Fin n → ℝ ↦ (inhomogeneousGraphKernel n ε w s).toReal :=
      ENNReal.measurable_toReal.comp
        ((Measure.measurable_coe (measurableSet_simpleGraph s)).comp
          (inhomogeneousGraphKernel n ε).measurable)
    rw [show (fun w : Fin n → ℝ ↦ (condGraphMeasure n ε w).real s) =
        fun w : Fin n → ℝ ↦ (inhomogeneousGraphKernel n ε w s).toReal from
      funext fun w ↦ by rw [inhomogeneousGraphKernel_apply, measureReal_def]]
    exact hmeas.aestronglyMeasurable
  · rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma integrable_edgeConnProb_M_prod {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) (j k : Fin n) :
    Integrable (fun w : Fin n → ℝ ↦ edgeConnProb ε M (w j) * edgeConnProb ε M (w k))
      (paretoWeightMeasure n α) := by
  have : IsProbabilityMeasure (paretoWeightMeasure n α) :=
    isProbabilityMeasure_paretoWeightMeasure n hα
  refine Integrable.of_bound (by simp only [edgeConnProb_apply]; fun_prop :
    Measurable (fun w : Fin n → ℝ ↦
      edgeConnProb ε M (w j) * edgeConnProb ε M (w k))).aestronglyMeasurable 1 ?_
  filter_upwards [ae_paretoWeightMeasure_nonneg n hα] with w hw
  have h0j := edgeConnProb_nonneg hε hM (hw j); have h0k := edgeConnProb_nonneg hε hM (hw k)
  rw [Real.norm_of_nonneg (mul_nonneg h0j h0k)]
  exact (mul_le_of_le_one_left h0k (edgeConnProb_le_one _ _ _)).trans (edgeConnProb_le_one _ _ _)

private lemma condGraph_vertexTriangles_tail_le {n : ℕ} {α ε M δ : ℝ} (hα0 : 0 < α)
    (hε_nn : 0 ≤ ε) (hM_ge1 : 1 ≤ M) (hδ : 0 < δ) (hn_pos : 0 < n) (i₀ : Fin n)
    (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) :
    let t : ℝ := δ * α ^ 3 * Real.sqrt (n : ℝ) / 12
    (condGraphMeasure n ε w).real
        {G | δ ≤ 12 * vertexTriangles G i₀ / (α ^ 3 * Real.sqrt (n : ℝ))} ≤
      (if M < w i₀ then (1 : ℝ) else 0) +
        (if w i₀ ≤ M then
          ((1 / 6 : ℝ) * ∑ j ∈ Finset.univ.erase i₀, ∑ k ∈ (Finset.univ.erase i₀).erase j,
            edgeConnProb ε M (w j) * edgeConnProb ε M (w k)) / t
        else 0) := by
  intro t
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have ht_pos : 0 < t := div_pos (mul_pos (mul_pos hδ (pow_pos hα0 3)) hsqrt_pos) (by norm_num)
  by_cases hwi : M < w i₀
  · rw [ite_eq_left hwi, ite_eq_right (not_le.mpr hwi), add_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · rw [ite_eq_right hwi, ite_eq_left (not_lt.mp hwi), zero_add]
    have hsub : {G | δ ≤ 12 * vertexTriangles G i₀ / (α ^ 3 * Real.sqrt (n : ℝ))} ⊆
        {G | t ≤ vertexTriangles G i₀} := fun G hG ↦ by
      simp only [mem_ofPred_eq] at hG ⊢
      have := (le_div_iff₀ (mul_pos (pow_pos hα0 3) hsqrt_pos)).mp hG; dsimp only [t]; linarith
    have hmark : t * (condGraphMeasure n ε w).real {G | t ≤ vertexTriangles G i₀} ≤
        ∫ G, vertexTriangles G i₀ ∂(condGraphMeasure n ε w) :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun G ↦ by
        rw [vertexTriangles_apply]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
          Finset.sum_nonneg fun k _ ↦ ?_)
        have hed : ∀ u v : Fin n, 0 ≤ edgeInd G u v := fun u v ↦ by
          classical rw [edgeInd_apply]; split_ifs <;> norm_num
        exact mul_nonneg (mul_nonneg (hed _ _) (hed _ _)) (hed _ _))
        (integrable_condGraph ε w _) t
    refine ((measureReal_mono hsub).trans ((le_div_iff₀' ht_pos).mpr hmark)).trans
      (div_le_div_of_nonneg_right ?_ ht_pos.le)
    simp_rw [vertexTriangles_apply]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_condGraph ε w _]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    rw [integral_finsetSum _ fun k _ ↦ integrable_condGraph ε w _]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hij : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hik : i₀ ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [integral_condGraphMeasure_triangle_prod hε_nn hw hij hik hjk]
    have hmono_p : ∀ z : Fin n, edgeConnProb ε (w i₀) (w z) ≤ edgeConnProb ε M (w z) := fun z ↦ by
      simp only [edgeConnProb_apply]
      have hle1 : -ε * M * w z ≤ -ε * w i₀ * w z := by
        have : w i₀ ≤ M := not_lt.mp hwi; nlinarith [mul_nonneg hε_nn (hw z)]
      linarith [Real.exp_le_exp.mpr hle1]
    have h12 := mul_le_mul (hmono_p j) (hmono_p k)
      (edgeConnProb_nonneg hε_nn (hw i₀) (hw k))
      (edgeConnProb_nonneg hε_nn (zero_le_one.trans hM_ge1) (hw j))
    exact (mul_le_of_le_one_right (mul_nonneg
      (edgeConnProb_nonneg hε_nn (hw i₀) (hw j))
      (edgeConnProb_nonneg hε_nn (hw i₀) (hw k)))
      (edgeConnProb_le_one ε (w j) (w k))).trans h12

/-- For EVERY `α ∈ (0, 1)`, EVERY vertex selector `i`, and EVERY `δ > 0`, the single-vertex
triangle count satisfies `12 * vertexTriangles G (i n hn) / (α ^ 3 * Real.sqrt n) →^P 0`
at `ε_n = n ^ (-1 / α)`. -/
theorem theorem2_iv_vertexTriangles_tendsto_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n, 0 < n → Fin n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ if hn : 0 < n then
        (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
          {G | δ ≤ 12 * vertexTriangles G (i n hn) / (α ^ 3 * Real.sqrt (n : ℝ))}
      else 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_neg_atTop hα0).eventually (gt_mem_nhds (half_pos hη))))
  let M : ℝ := max M₀ 1
  have hM_ge1 : 1 ≤ M := le_max_right M₀ 1
  have hM_pow : M ^ (-α) < η / 2 := (hM₀ M (le_max_left M₀ 1)).2
  let C : ℝ := 2 * M ^ (2 * α) / (δ * α ^ 3 * (1 - α) ^ 2)
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ C / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv, mul_zero] using h0.const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsqrt_lim.eventually (gt_mem_nhds (half_pos hη)))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  rw [dite_eq_left hn_pos, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let ε : ℝ := (n : ℝ) ^ (-1 / α)
  have hε_nn : 0 ≤ ε := Real.rpow_nonneg (Nat.cast_nonneg n) _
  let i₀ := i n hn_pos
  let E : Set (SimpleGraph (Fin n)) :=
    {G | δ ≤ 12 * vertexTriangles G i₀ / (α ^ 3 * Real.sqrt (n : ℝ))}
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr
  let t : ℝ := δ * α ^ 3 * Real.sqrt (n : ℝ) / 12
  have ht_pos : 0 < t := div_pos (mul_pos (mul_pos hδ (pow_pos hα0 3)) hsqrt_pos) (by norm_num)
  have : IsProbabilityMeasure (paretoWeightMeasure n α) :=
    isProbabilityMeasure_paretoWeightMeasure n hα0
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have h_ind_int : Integrable (fun w : Fin n → ℝ ↦ if M < w i₀ then (1 : ℝ) else 0)
      (paretoWeightMeasure n α) :=
    Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const
      (measurable_pi_apply i₀)) measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  have h_pair_int : ∀ j k : Fin n, Integrable
      (fun w : Fin n → ℝ ↦ edgeConnProb ε M (w j) * edgeConnProb ε M (w k))
      (paretoWeightMeasure n α) := fun j k ↦
    integrable_edgeConnProb_M_prod hα0 hε_nn (zero_le_one.trans hM_ge1) j k
  have h_sum_int : Integrable (fun w : Fin n → ℝ ↦
      ((1 / 6 : ℝ) * ∑ j ∈ Finset.univ.erase i₀, ∑ k ∈ (Finset.univ.erase i₀).erase j,
        edgeConnProb ε M (w j) * edgeConnProb ε M (w k)) / t)
      (paretoWeightMeasure n α) :=
    ((integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      h_pair_int j k).const_mul _).div_const t
  let p_bound : (Fin n → ℝ) → ℝ := fun w ↦ (if M < w i₀ then (1 : ℝ) else 0) +
    ((1 / 6 : ℝ) * ∑ j ∈ Finset.univ.erase i₀, ∑ k ∈ (Finset.univ.erase i₀).erase j,
      edgeConnProb ε M (w j) * edgeConnProb ε M (w k)) / t
  have hE_le_p : (inhomogeneousGraphMeasure n α ε).real E ≤
      ∫ w, p_bound w ∂(paretoWeightMeasure n α) := by
    rw [inhomogeneousGraphMeasure_real_eq hα0 ε]
    refine integral_mono_ae (integrable_condGraph_real hα0 ε E) (h_ind_int.add h_sum_int)
      ((ae_paretoWeightMeasure_nonneg n hα0).mono fun w hw ↦ ?_)
    refine (condGraph_vertexTriangles_tail_le hα0 hε_nn hM_ge1 hδ hn_pos i₀ w hw).trans ?_
    dsimp only [p_bound]; gcongr
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (edgeConnProb_nonneg hε_nn (zero_le_one.trans hM_ge1) (hw j))
          (edgeConnProb_nonneg hε_nn (zero_le_one.trans hM_ge1) (hw k)))) ht_pos.le
  have hp_eval : ∫ w, p_bound w ∂(paretoWeightMeasure n α) ≤ M ^ (-α) + C / Real.sqrt (n : ℝ) := by
    change ∫ w, ((if M < w i₀ then (1 : ℝ) else 0) + _) ∂(paretoWeightMeasure n α) ≤ _
    rw [integral_add h_ind_int h_sum_int]
    have hterm1 : (∫ w, (if M < w i₀ then (1 : ℝ) else 0) ∂(paretoWeightMeasure n α)) =
        M ^ (-α) := by
      have hset : (fun w : Fin n → ℝ ↦ if M < w i₀ then (1 : ℝ) else 0) =
          ((fun w : Fin n → ℝ ↦ w i₀) ⁻¹' Ioi M).indicator 1 := by
        ext w; by_cases h : M < w i₀ <;> simp [h]
      rw [hset, integral_indicator_one (measurableSet_Ioi.preimage (measurable_pi_apply i₀)),
        (measurePreserving_eval_paretoWeightMeasure n hα0 i₀).measureReal_preimage
          measurableSet_Ioi.nullMeasurableSet,
        ProbabilityTheory.paretoMeasure_real_Ioi zero_lt_one hα0 hM_ge1, one_div,
        Real.inv_rpow (zero_le_one.trans hM_ge1), Real.rpow_neg (zero_le_one.trans hM_ge1)]
    have hterm2 : (∫ w, ((1 / 6 : ℝ) * ∑ j ∈ Finset.univ.erase i₀,
          ∑ k ∈ (Finset.univ.erase i₀).erase j,
            edgeConnProb ε M (w j) * edgeConnProb ε M (w k)) / t ∂(paretoWeightMeasure n α)) ≤
        C / Real.sqrt (n : ℝ) := by
      rw [integral_div, integral_const_mul,
        integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ h_pair_int j k]
      have hpair_eq : ∀ j ∈ Finset.univ.erase i₀, ∀ k ∈ (Finset.univ.erase i₀).erase j,
          (∫ w, edgeConnProb ε M (w j) * edgeConnProb ε M (w k) ∂(paretoWeightMeasure n α)) =
            (∫ x, (1 - Real.exp (-(ε * M) * x)) ∂(paretoMeasure 1 α)) ^ 2 := fun j _ k hk ↦ by
        rw [integral_paretoWeightMeasure_pair hα0 (Finset.ne_of_mem_erase hk).symm
          (g := fun x y ↦ edgeConnProb ε M x * edgeConnProb ε M y)
          (by simp only [edgeConnProb_apply]; fun_prop :
            Measurable fun p : ℝ × ℝ ↦
              edgeConnProb ε M p.1 * edgeConnProb ε M p.2).aestronglyMeasurable,
          integral_prod_mul (edgeConnProb ε M) (edgeConnProb ε M), ← sq]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [edgeConnProb_apply]; ring_nf)
      have h1_le := integral_pareto_one_sub_exp_le hα0 hα1
        (mul_nonneg hε_nn (zero_le_one.trans hM_ge1))
      let B : ℝ := (1 / (1 - α)) ^ 2 * (n : ℝ) ^ (-2 : ℝ) * M ^ (2 * α)
      have hsq_bound : (∫ x, (1 - Real.exp (-(ε * M) * x)) ∂(paretoMeasure 1 α)) ^ 2 ≤ B := by
        refine (pow_le_pow_left₀ h1_le.1 h1_le.2 2).trans_eq ?_
        rw [mul_pow, Real.mul_rpow hε_nn (zero_le_one.trans hM_ge1), mul_pow,
          ← Real.rpow_mul (Nat.cast_nonneg n), show (-1 / α) * α = -1 by field_simp [hα0.ne'],
          Real.rpow_neg_one, ← Real.rpow_mul_natCast (zero_le_one.trans hM_ge1),
          show α * ((2 : ℕ) : ℝ) = 2 * α by ring, ← Real.rpow_natCast (n : ℝ)⁻¹ 2,
          Real.inv_rpow hnr.le, ← Real.rpow_neg hnr.le]
        dsimp only [B]; norm_num; ring
      have hsum_le : ∑ j ∈ Finset.univ.erase i₀,
          (∫ w, ∑ k ∈ (Finset.univ.erase i₀).erase j,
            edgeConnProb ε M (w j) * edgeConnProb ε M (w k) ∂(paretoWeightMeasure n α)) ≤
          (1 / (1 - α)) ^ 2 * M ^ (2 * α) := by
        calc ∑ j ∈ Finset.univ.erase i₀,
              (∫ w, ∑ k ∈ (Finset.univ.erase i₀).erase j,
                edgeConnProb ε M (w j) * edgeConnProb ε M (w k) ∂(paretoWeightMeasure n α))
            ≤ ∑ _j ∈ Finset.univ.erase i₀, (n : ℝ) * B := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [integral_finsetSum _ fun k _ ↦ h_pair_int j k]
              calc ∑ k ∈ (Finset.univ.erase i₀).erase j,
                    ∫ w, edgeConnProb ε M (w j) * edgeConnProb ε M (w k) ∂(paretoWeightMeasure n α)
                  = (((Finset.univ.erase i₀).erase j).card : ℝ) *
                      (∫ x, (1 - Real.exp (-(ε * M) * x)) ∂(paretoMeasure 1 α)) ^ 2 := by
                    rw [Finset.sum_congr rfl fun k hk ↦ hpair_eq j hj k hk, Finset.sum_const,
                      nsmul_eq_mul]
                _ ≤ (n : ℝ) * B := mul_le_mul (by exact_mod_cast (Finset.card_erase_le.trans
                    (Finset.card_erase_le.trans (Finset.card_fin n).le)))
                    hsq_bound (sq_nonneg _) hnr.le
          _ ≤ (n : ℝ) * ((n : ℝ) * B) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_erase_le.trans (Finset.card_fin n).le))
                (mul_nonneg hnr.le (by positivity))
          _ = (1 / (1 - α)) ^ 2 * M ^ (2 * α) := by
              rw [show (n : ℝ) * ((n : ℝ) * B) =
                ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) * ((1 / (1 - α)) ^ 2 * M ^ (2 * α)) by
                dsimp only [B]; rw [Real.rpow_two]; ring,
                ← Real.rpow_add hnr, add_neg_cancel, Real.rpow_zero, one_mul]
      calc ((1 / 6 : ℝ) * ∑ j ∈ Finset.univ.erase i₀,
              (∫ w, ∑ k ∈ (Finset.univ.erase i₀).erase j,
                edgeConnProb ε M (w j) * edgeConnProb ε M (w k) ∂(paretoWeightMeasure n α))) / t
          ≤ ((1 / 6 : ℝ) * ((1 / (1 - α)) ^ 2 * M ^ (2 * α))) / t :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              ht_pos.le
        _ = C / Real.sqrt (n : ℝ) := by
            dsimp only [C, t]
            field_simp [hδ.ne', hα0.ne', hsqrt_pos.ne', show (1 - α : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hN_bound : C / Real.sqrt (n : ℝ) < η / 2 := hN n (le_trans (le_max_left N 1) hn)
  exact (hE_le_p.trans hp_eval).trans_lt (by linarith)

private lemma vertexTriangles_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    0 ≤ vertexTriangles G i := by
  rw [vertexTriangles_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ ?_)
  have hed : ∀ u v : Fin n, 0 ≤ edgeInd G u v := fun u v ↦ by
    classical rw [edgeInd_apply]; split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (hed _ _) (hed _ _)) (hed _ _)

/-- For EVERY `α ∈ (0, 1)`, EVERY vertex selector `i`, and EVERY `δ > 0`, the ratio
`vertexTriangles G (i n hn) / E[vertexTriangles G (i n hn)]` converges in probability to `0`
at the critical scaling `ε_n = n ^ (-1 / α)`. -/
theorem theorem2_iv_vertexTriangles_div_expect_tendsto_zero
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : ∀ n, 0 < n → Fin n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ if hn : 0 < n then
        (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
          {G | δ ≤ |vertexTriangles G (i n hn) /
            (∫ H, vertexTriangles H (i n hn)
              ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))))|}
      else 0) atTop (𝓝 0) := by
  let L : ℝ := -Real.Gamma (-α / 2) ^ 3
  have hL_pos : 0 < L := by
    have h3 : 0 < (-Real.Gamma (-α / 2)) ^ 3 := pow_pos (neg_gamma_neg_half_pos hα0 hα1) 3
    rwa [show (-Real.Gamma (-α / 2)) ^ 3 = L by dsimp only [L]; ring] at h3
  let c : ℝ := (α ^ 3 / 12) * L
  have hc_pos : 0 < c := mul_pos (div_pos (pow_pos hα0 3) (by norm_num)) hL_pos
  have hcrit : (fun n : ℕ ↦ if hn : 0 < n then
        ∫ H, vertexTriangles H (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
      else 0) ~[atTop] (fun n : ℕ ↦ c * Real.sqrt (n : ℝ)) :=
    (theorem2_iii_critical hα0 hα1 i).congr_right (Eventually.of_forall fun n ↦ by
      dsimp only [c, L]; ring)
  have hne : ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hc_pos.ne' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hratio : Tendsto (fun n : ℕ ↦
      (if hn : 0 < n then
        ∫ H, vertexTriangles H (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
      else 0) / (c * Real.sqrt (n : ℝ))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hcrit
  have hhalf : ∀ᶠ n in atTop, (1 / 2 : ℝ) <
      (if hn : 0 < n then
        ∫ H, vertexTriangles H (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
      else 0) / (c * Real.sqrt (n : ℝ)) :=
    hratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hδ' : 0 < δ * (L / 2) := mul_pos hδ (half_pos hL_pos)
  have hzero' := theorem2_iv_vertexTriangles_tendsto_zero hα0 hα1 i hδ'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero'
    (Eventually.of_forall fun n ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]) ?_
  filter_upwards [eventually_ge_atTop 1, hhalf] with n hn hhalf_n
  have : IsProbabilityMeasure (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) :=
    isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _
  have hn_pos : 0 < n := by omega
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hc_sqrt_pos : 0 < c * Real.sqrt (n : ℝ) := mul_pos hc_pos hsqrt_pos
  rw [dite_eq_left hn_pos] at hhalf_n
  rw [dite_eq_left hn_pos, dite_eq_left hn_pos]
  let E_n : ℝ := ∫ H, vertexTriangles H (i n hn_pos)
    ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
  have hE_ge : (c / 2) * Real.sqrt (n : ℝ) ≤ E_n := by
    have hlt := (lt_div_iff₀ hc_sqrt_pos).mp hhalf_n
    change (1 / 2 : ℝ) * (c * Real.sqrt (n : ℝ)) < E_n at hlt
    linarith
  have hE_pos : 0 < E_n := lt_of_lt_of_le (mul_pos (half_pos hc_pos) hsqrt_pos) hE_ge
  refine measureReal_mono fun G hG ↦ ?_
  simp only [mem_ofPred_eq] at hG ⊢
  rw [abs_of_nonneg (div_nonneg (vertexTriangles_nonneg G (i n hn_pos)) hE_pos.le)] at hG
  have hmul := (le_div_iff₀ hE_pos).mp hG
  have hlow : δ * ((c / 2) * Real.sqrt (n : ℝ)) ≤ vertexTriangles G (i n hn_pos) :=
    (mul_le_mul_of_nonneg_left hE_ge hδ.le).trans hmul
  refine (le_div_iff₀ (mul_pos (pow_pos hα0 3) hsqrt_pos)).mpr ?_
  calc (δ * (L / 2)) * (α ^ 3 * Real.sqrt (n : ℝ))
      = 12 * (δ * ((c / 2) * Real.sqrt (n : ℝ))) := by dsimp only [c]; ring
    _ ≤ 12 * vertexTriangles G (i n hn_pos) := by linarith

/-- Pointwise refutation of the literal `v3` single-vertex triangle concentration claim: for EVERY
`α ∈ (0, 1)` and EVERY vertex selector `i`, there exists `δ > 0` such that
`vertexTriangles G (i n hn) / E[vertexTriangles G (i n hn)]` does NOT converge in probability
to `1`. -/
theorem theorem2_iv_vertexTriangles_not_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n, 0 < n → Fin n) :
    ∃ δ : ℝ, 0 < δ ∧ ¬ Tendsto (fun n : ℕ ↦ if hn : 0 < n then
        (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
          {G | δ ≤ |vertexTriangles G (i n hn) /
            (∫ H, vertexTriangles H (i n hn)
              ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) - 1|}
      else 0) atTop (𝓝 0) := by
  refine ⟨1 / 2, by norm_num, fun hlim ↦ ?_⟩
  have hzero := theorem2_iv_vertexTriangles_div_expect_tendsto_zero
    hα0 hα1 i (by norm_num : (0 : ℝ) < 1 / 2)
  have hge_one : ∀ᶠ n in atTop,
      (1 : ℝ) - (if hn : 0 < n then
        (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
          {G | (1 / 2 : ℝ) ≤ |vertexTriangles G (i n hn) /
            (∫ H, vertexTriangles H (i n hn)
              ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))))|}
      else 0) ≤
      (if hn : 0 < n then
        (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
          {G | (1 / 2 : ℝ) ≤ |vertexTriangles G (i n hn) /
            (∫ H, vertexTriangles H (i n hn)
              ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) - 1|}
      else 0) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : IsProbabilityMeasure (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) :=
      isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _
    rw [dite_eq_left (by omega : 0 < n), dite_eq_left (by omega : 0 < n)]
    let E_n : ℝ := ∫ H, vertexTriangles H (i n (by omega))
      ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
    let A : Set (SimpleGraph (Fin n)) :=
      {G | (1 / 2 : ℝ) ≤ |vertexTriangles G (i n (by omega)) / E_n - 1|}
    let B : Set (SimpleGraph (Fin n)) :=
      {G | (1 / 2 : ℝ) ≤ |vertexTriangles G (i n (by omega)) / E_n|}
    have hcomp : Aᶜ ⊆ B := fun G hG ↦ by
      simp only [A, B, mem_compl_iff, mem_ofPred_eq, not_le] at hG ⊢
      have hgt : (1 / 2 : ℝ) < vertexTriangles G (i n (by omega)) / E_n := by
        linarith [(abs_lt.mp hG).1]
      exact hgt.le.trans (le_abs_self _)
    have hsum : (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real A +
        (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real Aᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_simpleGraph A)
    have hle := measureReal_mono (μ := inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) hcomp
    linarith
  have hlim1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (if hn : 0 < n then
      (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
        {G | (1 / 2 : ℝ) ≤ |vertexTriangles G (i n hn) /
          (∫ H, vertexTriangles H (i n hn)
            ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))))|}
    else 0)) atTop (𝓝 1) := by simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have hone_le_zero := le_of_tendsto_of_tendsto hlim1 hlim hge_one
  linarith

/-- Standard Lean axioms disproof of the literal `v3` single-vertex triangle concentration claim at
the critical scaling `ε_n = n ^ (-1 / α)`: `Δ_n(i) / E[Δ_n(i)]` does not converge in probability
to `1`. -/
theorem theorem2_iv_vertexTriangles_false :
    ¬ (∀ {α : ℝ}, 0 < α → α < 1 → ∀ (i : ∀ n, 0 < n → Fin n) {δ : ℝ}, 0 < δ →
      Tendsto (fun n : ℕ ↦ if hn : 0 < n then
          (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
            {G | δ ≤ |vertexTriangles G (i n hn) /
              (∫ H, vertexTriangles H (i n hn)
                ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) - 1|}
        else 0) atTop (𝓝 0)) := by
  intro hall
  obtain ⟨δ, hδ, hnot⟩ := theorem2_iv_vertexTriangles_not_tendsto
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (fun _ hn ↦ ⟨0, hn⟩)
  exact hnot (hall (by norm_num) (by norm_num) (fun _ hn ↦ ⟨0, hn⟩) hδ)

/-! ### 2. Standing Non-Vacuity Witness -/

/-- Non-vacuity of the standing hypotheses: `α = 1 / 2` satisfies `0 < α < 1`, the critical
sequence `ε_n = n ^ (-2)` is positive and tends to `0`, both limiting constants are strictly
positive, and both `E[Δ_3] > 0` and `E[Δ_3(0)] > 0` at `n = 3`. -/
theorem triangles_wedges_standing_nonvacuous :
    ∃ (α : ℝ), 0 < α ∧ α < 1 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / α)) atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 < n → 0 < (n : ℝ) ^ (-1 / α)) ∧
      0 < wedgeAsympConst α ∧
      0 < -Real.Gamma (-α / 2) ^ 3 ∧
      0 < ∫ G, totalTriangles G
        ∂(inhomogeneousGraphMeasure 3 α ((3 : ℝ) ^ (-1 / α))) ∧
      0 < ∫ G, vertexTriangles G ⟨0, by norm_num⟩
        ∂(inhomogeneousGraphMeasure 3 α ((3 : ℝ) ^ (-1 / α))) := by
  let α : ℝ := 1 / 2; let ε : ℝ := (3 : ℝ) ^ (-1 / α)
  have hα0 : 0 < α := by norm_num
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) _
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hae₁ := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  have hae₃ : ∀ᵐ p : ℝ × ℝ × ℝ ∂(μ.prod (μ.prod μ)), 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.prod μ)).ae hae₁ |>.and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.prod μ)).ae
        ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hae₁ |>.and
          ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hae₁)))
  let f : ℝ × ℝ × ℝ → ℝ := fun p ↦
    edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 * edgeConnProb ε p.2.1 p.2.2
  have hpos_ae : ∀ᵐ p ∂(μ.prod (μ.prod μ)), 0 < f p := hae₃.mono fun p ⟨hp1, hp2, hp3⟩ ↦ by
    have hep : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → 0 < edgeConnProb ε x y := fun x y hx hy ↦ by
      simp only [edgeConnProb_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [mul_pos (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)]
    exact mul_pos (mul_pos (hep p.1 p.2.1 hp1 hp2) (hep p.1 p.2.2 hp1 hp3))
      (hep p.2.1 p.2.2 hp2 hp3)
  have hint : Integrable f (μ.prod (μ.prod μ)) := by
    refine Integrable.of_bound (by simp only [f, edgeConnProb_apply]; fun_prop :
      Measurable f).aestronglyMeasurable 1 (hae₃.mono fun p ⟨hp1, hp2, hp3⟩ ↦ ?_)
    have h01 := edgeConnProb_nonneg hε0.le (zero_le_one.trans hp1) (zero_le_one.trans hp2)
    have h02 := edgeConnProb_nonneg hε0.le (zero_le_one.trans hp1) (zero_le_one.trans hp3)
    have h03 := edgeConnProb_nonneg hε0.le (zero_le_one.trans hp2) (zero_le_one.trans hp3)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h01 h02) h03)]
    exact (mul_le_of_le_one_left h03
      ((mul_le_of_le_one_left h02 (edgeConnProb_le_one _ _ _)).trans
        (edgeConnProb_le_one _ _ _))).trans (edgeConnProb_le_one _ _ _)
  have hI_pos : 0 < ∫ p, f p ∂(μ.prod (μ.prod μ)) := by
    rw [integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) hint]
    have hsupp_ae : Function.support f =ᵐ[μ.prod (μ.prod μ)] Set.univ :=
      eventuallyEqSet_univ.mpr (hpos_ae.mono fun p hp ↦ Function.mem_support.mpr hp.ne')
    rw [measure_congr hsupp_ae, measure_univ]; positivity
  refine ⟨α, hα0, by norm_num,
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / (1 / 2 : ℝ))).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [α],
    fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _,
    wedgeAsympConst_pos hα0 (by norm_num), ?_, ?_, ?_⟩
  · have h3 : 0 < (-Real.Gamma (-α / 2)) ^ 3 :=
      pow_pos (neg_gamma_neg_half_pos hα0 (by norm_num)) 3
    rwa [show (-Real.Gamma (-α / 2)) ^ 3 = -Real.Gamma (-α / 2) ^ 3 by ring] at h3
  · rw [integral_inhomogeneousGraphMeasure_totalTriangles hα0 hε0.le,
      show ((3 : ℕ) : ℝ) * (((3 - 1 : ℕ) : ℝ) * ((3 - 2 : ℕ) : ℝ)) / 6 = 1 by norm_num, one_mul]
    exact hI_pos
  · rw [integral_inhomogeneousGraphMeasure_vertexTriangles hα0 hε0.le ⟨0, by norm_num⟩,
      show (((3 - 1 : ℕ) : ℝ) * ((3 - 2 : ℕ) : ℝ)) / 6 = 1 / 3 by norm_num]
    exact mul_pos (by norm_num) hI_pos

end Papers.arxiv_2212_08462

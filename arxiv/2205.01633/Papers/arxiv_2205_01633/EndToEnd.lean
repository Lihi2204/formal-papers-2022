/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01633.Convergence
public import Papers.arxiv_2205_01633.SurrogateTransfer

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Integration

/-!
# End-to-End Integration and Output Counterexample for Z-ProxSG

End-to-end integration of the surrogate convergence rate, Moreau-envelope near-stationarity,
and surrogate-to-original transfer bounds for Algorithm `Z-ProxSG` in Spyridon Pougkakiotis and
Dionysios S. Kalogerias, *A Zeroth-order Proximal Stochastic Gradient Method for Weakly Convex
Stochastic Optimization* (`arXiv:2205.01633`):

1. **Unconditional & conditional end-to-end rates**: unconditional $L^2$ and $L^1$ original-problem
   Moreau-envelope convergence rates at the proximal projection `xhat_{t*} = prox_{(2ρ)⁻¹ φ_μ}`
   of the randomized Z-ProxSG return point under `zProxSGConstStep` (requiring zero extra
   subdifferential sub-Lipschitz assumptions), together with conditional transfer at `x_{t*}`.
2. **Concrete Z-ProxSG output counterexample (Erratum #4 end-to-end)**: an explicit `Z-ProxSG`
   run (`T = 1`, `α = 1 / 2`, `x₀ = 0`, `r(x) = (1 / 2) x²`, `F(x, z) = z * x`,
   `C(z) = max |z| (1 / 100) > 0`, `μ = 10⁻⁶`, `L = 1 / 9`, `ρ = 1`, `barρ = 2`) verifying all
   process and $L^1$ stationarity hypotheses on the actual randomized iterate `x_{t*}`
   (`∫ C(ξ 0)² = 10099 / 1000000 ≤ (1 / 9)²`, `∫ infDist = 1 / 600`) while strictly violating the
   paper's claimed $L^2$ expectation bound (`29 / 2250000 < 1 / 1350`).

## Main declarations

* **End-to-end convergence & original-problem stationarity**:
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.integral_norm_grad_moreauEnvelope_surrogate_and_orig`,
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_sq_of_constStep`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_sq_of_infDist`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_le_of_infDist`.
* **End-to-end Erratum #4 Z-ProxSG counterexample**:
  `Papers.«arxiv-2205.01633».exists_zProxSGIterate_L1_counterexample`.

## Source correspondence

Anchored to `arXiv:2205.01633`:
* `\label{theorem: convergence general case}` (Section 3.1, lines 278–310), Moreau-envelope
  near-stationarity (lines 311–312), and
  `\label{theorem: bound on Moreau envelope gradient of original problem}` (lines 323–345):
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_surrogate_and_orig`,
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_sq_of_constStep`,
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_sq_of_infDist`,
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_le_of_infDist`.

## Formalization notes

* **Erratum #4 end-to-end (`\label{theorem: bound on Moreau envelope gradient of original problem}`,
  lines 326–327 & 344)**:
  `exists_zProxSGIterate_L1_counterexample` refutes the $L^1$-to-$L^2$ expectation transfer claim
  directly on an actual randomized return point `zProxSGIterate ... p.2 p.1` of Algorithm
  `Z-ProxSG` (`T = 1`, `α = 1 / 2`, `x₀ = 0`, `r(x) = (1 / 2) x²`, `F(x, z) = z * x`,
  `C(z) = max |z| (1 / 100) > 0`, `μ = 10⁻⁶`, `L = 1 / 9`, `ρ = 1`, `barρ = 2`), where
  `∫ C(ξ 0)² = 10099 / 1000000 ≤ (1 / 9)²` and `∫ infDist = 1 / 600` yet
  `29 / 2250000 < 1 / 1350 = ∫ ‖∇ φ^{1/2}(x_{t*})‖²`.
-/

@[expose] public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric NonsmoothOptimization
  ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 1. Product-Space Helpers and End-to-End Convergence Theorems -/

section EndToEndHelpers

private lemma measurable_uncurry_of_nat {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {f : ℕ → Ω → G} (hf : ∀ t : ℕ, Measurable (f t)) :
    Measurable (fun p : Ω × ℕ ↦ f p.2 p.1) := by
  intro s hs
  rw [show (fun p : Ω × ℕ ↦ f p.2 p.1) ⁻¹' s = ⋃ t : ℕ, ((f t) ⁻¹' s) ×ˢ ({t} : Set ℕ) by
    ext ⟨ω, t⟩; simp]
  exact MeasurableSet.iUnion fun t ↦ (hf t hs).prod (MeasurableSet.singleton t)

private lemma integrable_finsetSum_measure {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {ι : Type*} (s : Finset ι) (μ : ι → Measure α) (f : α → G)
    (h : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add_measure
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integrable_prod_zProxSGIndexMeasure {E Ω G : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup G]
    {P : Measure Ω} [SigmaFinite P] {α : ℕ → ℝ≥0} {T : ℕ}
    (hsum : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ)) {x : ℕ → Ω → E} {ψ : E → G}
    (hint : ∀ t ∈ Finset.range (T + 1), Integrable (fun ω ↦ ψ (x t ω)) P) :
    Integrable (fun p : Ω × ℕ ↦ ψ (x p.2 p.1)) (P.prod (zProxSGIndexMeasure α T)) := by
  have hm_pair (t : ℕ) : Measurable (fun ω : Ω ↦ (ω, t)) := measurable_id.prodMk measurable_const
  have hmap_dirac (t : ℕ) : P.map (fun ω : Ω ↦ (ω, t)) = P.prod (Measure.dirac t) := by
    refine (Measure.prod_eq fun s u hs hu ↦ ?_).symm
    rw [Measure.map_apply (hm_pair t) (MeasurableSet.prod hs hu)]
    by_cases htu : t ∈ u
    · rw [Measure.dirac_apply' _ hu, Set.indicator_of_mem htu, Pi.one_apply, mul_one]
      congr 1; ext ω; simp [htu]
    · rw [Measure.dirac_apply' _ hu, Set.indicator_of_notMem htu, mul_zero,
        show (fun ω : Ω ↦ (ω, t)) ⁻¹' (s ×ˢ u) = ∅ by ext ω; simp [htu], measure_empty]
  have hae_snd (t : ℕ) : ∀ᵐ p : Ω × ℕ ∂P.prod (Measure.dirac t), p.2 = t := by
    rw [← hmap_dirac t, ae_map_iff (hm_pair t).aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)]
    exact Eventually.of_forall fun _ ↦ rfl
  have hprod_eq : P.prod (zProxSGIndexMeasure α T) =
      ∑ t ∈ Finset.range (T + 1),
        ENNReal.ofReal (zProxSGWeight α T t) • P.prod (Measure.dirac t) := by
    have : IsProbabilityMeasure (zProxSGIndexMeasure α T) :=
      isProbabilityMeasure_zProxSGIndexMeasure hsum
    refine Measure.prod_eq fun s u hs hu ↦ ?_
    have hsum_prod :
        (∑ t ∈ Finset.range (T + 1),
          ENNReal.ofReal (zProxSGWeight α T t) • P.prod (Measure.dirac t)) (s ×ˢ u) =
        ∑ t ∈ Finset.range (T + 1),
          (ENNReal.ofReal (zProxSGWeight α T t) • P.prod (Measure.dirac t)) (s ×ˢ u) := by
      induction Finset.range (T + 1) using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    have hsum_nat :
        (∑ t ∈ Finset.range (T + 1),
          ENNReal.ofReal (zProxSGWeight α T t) • Measure.dirac t) u =
        ∑ t ∈ Finset.range (T + 1),
          (ENNReal.ofReal (zProxSGWeight α T t) • Measure.dirac t) u := by
      induction Finset.range (T + 1) using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    rw [zProxSGIndexMeasure_def, hsum_prod, hsum_nat]
    simp only [Finset.mul_sum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.prod_prod]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hasm_fst (t : ℕ) (ht : t ∈ Finset.range (T + 1)) :
      AEStronglyMeasurable (fun p : Ω × ℕ ↦ ψ (x t p.1)) (P.map (fun ω : Ω ↦ (ω, t))) := by
    have hfst : (P.map (fun ω : Ω ↦ (ω, t))).map Prod.fst = P := by
      rw [Measure.map_map measurable_fst (hm_pair t)]; exact Measure.map_id
    exact ((hint t ht).aestronglyMeasurable.mono_measure hfst.le).comp_measurable measurable_fst
  rw [hprod_eq]
  refine integrable_finsetSum_measure (Finset.range (T + 1)) _ _ fun t ht ↦ ?_
  have hterm : Integrable (fun p : Ω × ℕ ↦ ψ (x p.2 p.1)) (P.prod (Measure.dirac t)) :=
    (hmap_dirac t ▸ (integrable_map_measure (hasm_fst t ht) (hm_pair t).aemeasurable).2
      (hint t ht)).congr ((hae_snd t).mono fun p hp ↦ by simp [hp])
  exact hterm.smul_measure ENNReal.ofReal_ne_top

private lemma memLp_comp_lipschitz_endToEnd {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E → E} {K : ℝ≥0} (hg : LipschitzWith K g) {X : Ω → E} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ g (X ω)) 2 P := by
  have hasm := hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hasm).2
    (((integrable_const (2 * ‖g 0‖ ^ 2)).fun_add
      (((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX).const_mul
        (2 * (K : ℝ) ^ 2))).mono' (hasm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_))
  have hd := hg.dist_le_mul (X ω) 0; rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
  have hnorm : ‖g (X ω)‖ ≤ ‖g 0‖ + (K : ℝ) * ‖X ω‖ :=
    calc ‖g (X ω)‖ = ‖g 0 + (g (X ω) - g 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g 0‖ + ‖g (X ω) - g 0‖ := norm_add_le _ _
      _ ≤ ‖g 0‖ + (K : ℝ) * ‖X ω‖ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_nonneg (‖g 0‖ - (K : ℝ) * ‖X ω‖)]

private lemma isClosed_setOf_exists_mem_innerFrechetSubdiff_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_cont : Continuous f) (hr : IsClosedConvexProper r) (c : ℝ) :
    IsClosed {y : E |
      ∃ v ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) y, ‖v‖ ≤ c} := by
  refine IsSeqClosed.isClosed fun y y₀ hy htend ↦ ?_
  choose v hv_mem hv_norm using hy
  obtain ⟨v₀, hv₀_ball, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : E) c).tendsto_subseq fun k ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv_norm k
  have hv₀_norm : ‖v₀‖ ≤ c := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv₀_ball
  have hΦ_lsc : LowerSemicontinuous (compositeObj f r) :=
    lowerSemicontinuous_compositeObj hf_cont.lowerSemicontinuous hr.lowerSemicontinuous
  have hquad_y₀ : ∀ z : E, r z ≠ ⊤ →
      compositeObj f r y₀ ≤
        ((f z + (r z).toReal - (⟪v₀, z - y₀⟫ - (ρ / 2) * ‖z - y₀‖ ^ 2) : ℝ) : EReal) := by
    intro z hz
    set a : ℝ := f z + (r z).toReal - (⟪v₀, z - y₀⟫ - (ρ / 2) * ‖z - y₀‖ ^ 2)
    have hle_eps : ∀ ε : ℝ, 0 < ε → compositeObj f r y₀ ≤ ((a + ε : ℝ) : EReal) := by
      intro ε hε
      have hterm_tend : Tendsto
          (fun k : ℕ ↦ ⟪v (φ k), z - y (φ k)⟫ - (ρ / 2) * ‖z - y (φ k)‖ ^ 2)
          atTop (𝓝 (⟪v₀, z - y₀⟫ - (ρ / 2) * ‖z - y₀‖ ^ 2)) := by
        have hyφ : Tendsto (y ∘ φ) atTop (𝓝 y₀) := htend.comp hφ_mono.tendsto_atTop
        exact (hφ_tend.inner (tendsto_const_nhds.sub hyφ)).sub
          (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hyφ).norm.pow 2))
      have hev_ge := hterm_tend.eventually (Ici_mem_nhds (by linarith :
        ⟪v₀, z - y₀⟫ - (ρ / 2) * ‖z - y₀‖ ^ 2 - ε < ⟪v₀, z - y₀⟫ - (ρ / 2) * ‖z - y₀‖ ^ 2))
      refine (hΦ_lsc.isClosed_preimage ((a + ε : ℝ) : EReal)).mem_of_tendsto
        (htend.comp hφ_mono.tendsto_atTop) ?_
      filter_upwards [hev_ge] with k hk
      have hsup := (mem_innerFrechetSubdiff_compositeObj_iff_quadratic_support hf_wc hr).1
        (hv_mem (φ k)) |>.2 z
      have hyk_top : r (y (φ k)) ≠ ⊤ :=
        ((mem_innerFrechetSubdiff_compositeObj_iff_quadratic_support hf_wc hr).1
          (hv_mem (φ k))).1
      rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot _) hyk_top,
        ← coe_add_toReal_eq_compositeObj (hr.ne_bot _) hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
        at hsup
      change compositeObj f r (y (φ k)) ≤ ((a + ε : ℝ) : EReal)
      rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot _) hyk_top, EReal.coe_le_coe_iff]
      dsimp only [a]; linarith
    by_contra hlt; push Not at hlt
    cases hval : compositeObj f r y₀ with
    | bot => rw [hval] at hlt; exact not_lt_of_ge bot_le hlt
    | top =>
        have h1 := hle_eps 1 zero_lt_one; rw [hval, top_le_iff] at h1
        exact absurd h1 (EReal.coe_ne_top _)
    | coe b =>
        rw [hval, EReal.coe_lt_coe_iff] at hlt
        have h1 := hle_eps ((b - a) / 2) (by linarith); rw [hval, EReal.coe_le_coe_iff] at h1
        linarith
  obtain ⟨z₀, hz₀⟩ := hr.exists_ne_top
  have hy₀_top : r y₀ ≠ ⊤ := by
    have h0 := hquad_y₀ z₀ hz₀; intro htop
    rw [compositeObj_apply, htop, EReal.coe_add_top, top_le_iff] at h0
    exact absurd h0 (EReal.coe_ne_top _)
  refine ⟨v₀, (mem_innerFrechetSubdiff_compositeObj_iff_quadratic_support hf_wc hr).2
    ⟨hy₀_top, fun z ↦ ?_⟩, hv₀_norm⟩
  rcases eq_or_ne (r z) ⊤ with hz | hz
  · simp only [compositeObj_apply, hz, EReal.coe_add_top, le_top]
  · have hq := hquad_y₀ z hz
    rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot y₀) hy₀_top, EReal.coe_le_coe_iff] at hq
    rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot y₀) hy₀_top,
      ← coe_add_toReal_eq_compositeObj (hr.ne_bot z) hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

private lemma measurable_infDist_zero_innerFrechetSubdiff_compositeObj {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ρ : ℝ} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_cont : Continuous f) (hr : IsClosedConvexProper r) :
    Measurable (fun x : E ↦
      Metric.infDist (0 : E) (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x)) := by
  refine measurable_of_Iic fun c ↦ ?_
  by_cases hc : c < 0
  · have hemp : (fun x : E ↦ Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x)) ⁻¹' Set.Iic c = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hc Metric.infDist_nonneg
    rw [hemp]; exact MeasurableSet.empty
  · push Not at hc
    set D : Set E :=
      {y : E | (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) y).Nonempty}
    have hD_eq : D = ⋃ n : ℕ, {y : E |
        ∃ v ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) y, ‖v‖ ≤ (n : ℝ)} := by
      ext y; simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨_, v, hv, _⟩ ↦ ⟨v, hv⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖v‖; exact ⟨n, v, hv, hn⟩
    have hD_meas : MeasurableSet D := by
      rw [hD_eq]
      exact MeasurableSet.iUnion fun n ↦
        (isClosed_setOf_exists_mem_innerFrechetSubdiff_norm_le hf_wc hf_cont hr n).measurableSet
    have hpre : (fun x : E ↦ Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x)) ⁻¹' Set.Iic c =
        Dᶜ ∪ {y : E |
          ∃ v ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) y, ‖v‖ ≤ c} := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq, D]
      constructor
      · intro hle
        by_cases hne : (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x).Nonempty
        · right
          exact (exists_mem_innerFrechetSubdiff_compositeObj_norm_le_iff_infDist_le
            hf_wc hr x c).2 ⟨hne, hle⟩
        · left; exact hne
      · rintro (hnot | ⟨v, hv, hvn⟩)
        · rw [Set.not_nonempty_iff_eq_empty.1 hnot, Metric.infDist_empty]; exact hc
        · exact ((exists_mem_innerFrechetSubdiff_compositeObj_norm_le_iff_infDist_le
            hf_wc hr x c).1 ⟨v, hv, hvn⟩).2
    rw [hpre]
    exact hD_meas.compl.union
      (isClosed_setOf_exists_mem_innerFrechetSubdiff_norm_le hf_wc hf_cont hr c).measurableSet

private lemma hasLaw_fst_infinitePi_prod {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] (t : ℕ) :
    HasLaw (fun ω : (ℕ → E) × (ℕ → Ξ) ↦ ω.1 t) (stdGaussian E)
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ Q))) := by
  refine ⟨((measurable_pi_apply t).comp measurable_fst).aemeasurable, ?_⟩
  change ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))).map ((fun f : ℕ → E ↦ f t) ∘ Prod.fst) =
    stdGaussian E
  rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdGaussian E) t).map_eq

private lemma map_snd_infinitePi_prod {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    {μE : Measure E} [IsProbabilityMeasure μE] {Q : Measure Ξ} [IsProbabilityMeasure Q] (t : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ μE)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))).map
      (fun ω : (ℕ → E) × (ℕ → Ξ) ↦ ω.2 t) = Q := by
  change ((Measure.infinitePi (fun _ : ℕ ↦ μE)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))).map ((fun f : ℕ → Ξ ↦ f t) ∘ Prod.snd) = Q
  rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) t).map_eq

private lemma iIndepFun_fst_infinitePi_prod {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] :
    iIndepFun (fun t (ω : (ℕ → E) × (ℕ → Ξ)) ↦ ω.1 t)
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ Q))) := by
  have hmU : ∀ t : ℕ, Measurable (fun ω : (ℕ → E) × (ℕ → Ξ) ↦ ω.1 t) := fun t ↦
    (measurable_pi_apply t).comp measurable_fst
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmU]
  change ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact congrArg Measure.infinitePi (funext fun t ↦
    (hasLaw_fst_infinitePi_prod (E := E) (Ξ := Ξ) (Q := Q) t).map_eq.symm)

private lemma iIndepFun_snd_infinitePi_prod {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    {μE : Measure E} [IsProbabilityMeasure μE] {Q : Measure Ξ} [IsProbabilityMeasure Q] :
    iIndepFun (fun t (ω : (ℕ → E) × (ℕ → Ξ)) ↦ ω.2 t)
      ((Measure.infinitePi (fun _ : ℕ ↦ μE)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))) := by
  have hmξ : ∀ t : ℕ, Measurable (fun ω : (ℕ → E) × (ℕ → Ξ) ↦ ω.2 t) := fun t ↦
    (measurable_pi_apply t).comp measurable_snd
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmξ]
  change ((Measure.infinitePi (fun _ : ℕ ↦ μE)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))).map Prod.snd = _
  rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact congrArg Measure.infinitePi (funext fun t ↦
    (map_snd_infinitePi_prod (μE := μE) (Q := Q) t).symm)

private lemma isZProxSGProcess_infinitePi {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ]
    {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {F : E → Ξ → ℝ} {r : E → EReal} {ρ : ℝ} {C : Ξ → ℝ}
    (hswc : IsStochasticWeaklyConvex
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q)))
      F (fun ω ↦ ω.2 0) ρ C)
    (hr : IsClosedConvexProper r) :
    IsZProxSGProcess
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q)))
      F r ρ C (fun t ω ↦ ω.1 t) (fun t ω ↦ ω.2 t) :=
  ⟨hswc, hr, fun t ↦ (measurable_pi_apply t).comp measurable_fst,
    fun t ↦ (measurable_pi_apply t).comp measurable_snd,
    fun t ↦ hasLaw_fst_infinitePi_prod t, iIndepFun_fst_infinitePi_prod,
    fun t ↦ ⟨((measurable_pi_apply t).comp measurable_snd).aemeasurable,
      ((measurable_pi_apply 0).comp measurable_snd).aemeasurable,
      by rw [map_snd_infinitePi_prod t, map_snd_infinitePi_prod 0]⟩,
    iIndepFun_snd_infinitePi_prod, indepFun_prod measurable_id measurable_id⟩

end EndToEndHelpers

section EndToEndRates

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **End-to-end $L^1$ & $L^2$ surrogate-and-original convergence theorem for Z-ProxSG**:
under `IsZProxSGProcess` on a nontrivial space `E`, `∫ C(ξ 0)² ≤ L²` (`0 < L`), `0 < μ`, `0 < ρ`,
`0 < Δ`, lower bound `φ_min` on the smoothed composite surrogate, `φ_μ^{1/(2ρ)}(x₀) - φ_min ≤ Δ`,
and constant step size `α = zProxSGConstStep (finrank ℝ E) ρ Δ L T`, both the randomized return
point `x_{t*}` and its proximal projection `xhat_{t*} = prox_{(2ρ)⁻¹ φ_μ}(x_{t*})` satisfy:
1. expected squared surrogate Moreau gradient `≤ M`;
2. expected proximal displacement `∫ ‖xhat_{t*} - x_{t*}‖ ≤ (2 * ρ)⁻¹ * √M`;
3. surrogate objective improvement `φ_μ(xhat_{t*}) ≤ φ_μ(x_{t*})` everywhere;
4. expected surrogate subgradient residual `∫ infDist 0 (∂φ_μ(xhat_{t*})) ≤ √M`;
5. expected $L^1$ original-problem Moreau gradient
   `∫ ‖∇ φ^{1/(2ρ)}(xhat_{t*})‖ ≤ 2 * √M + (2 * ρ) * √((2 * μ * L * √d) / ρ)`;
6. expected $L^2$ original-problem Moreau gradient
   `∫ ‖∇ φ^{1/(2ρ)}(xhat_{t*})‖² ≤ 4 * (M + 4 * ρ * μ * L * √d)`. -/
theorem IsZProxSGProcess.integral_norm_grad_moreauEnvelope_surrogate_and_orig
    [Nontrivial E]
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ μ φ_min Δ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    (hL_pos : 0 < (L : ℝ)) (hμ : 0 < μ) (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hmin : ∀ y : E, (φ_min : EReal) ≤
      compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r y)
    (x₀ : E) (T : ℕ)
    (hΔ_ge : TauCeti.moreauEnvelope
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩ x₀ - φ_min ≤ Δ) :
    let d : ℕ := Module.finrank ℝ E
    let γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
    let f := Optimization.expectedObjective P F (ξ 0)
    let fμ := gaussianSmoothedFun μ f
    let α : ℝ≥0 := zProxSGConstStep d ρ Δ (L : ℝ) T
    let P_out : Measure (Ω × ℕ) := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
    let x_out : Ω × ℕ → E := fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ p.2 p.1
    let xhat_out : Ω × ℕ → E := fun p ↦ TauCeti.proximalMap (compositeObj fμ r) γ (x_out p)
    let M : ℝ := 8 * max ((Δ * ρ) / ((T : ℝ) + 1))
      ((L : ℝ) * Real.sqrt ((Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1)))
    ∫ p, ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ^ 2 ∂P_out ≤ M ∧
      ∫ p, ‖xhat_out p - x_out p‖ ∂P_out ≤ (2 * ρ)⁻¹ * Real.sqrt M ∧
      (∀ p : Ω × ℕ, compositeObj fμ r (xhat_out p) ≤ compositeObj fμ r (x_out p)) ∧
      ∫ p, Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r) (xhat_out p)) ∂P_out ≤
        Real.sqrt M ∧
      ∫ p, ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) (xhat_out p)‖ ∂P_out ≤
        2 * Real.sqrt M + (2 * ρ) * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (d : ℝ)) / ρ) ∧
      ∫ p, ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) (xhat_out p)‖ ^ 2 ∂P_out ≤
        4 * (M + 4 * ρ * μ * (L : ℝ) * Real.sqrt (d : ℝ)) := by
  dsimp only
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  set d : ℕ := Module.finrank ℝ E
  set γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
  set f := Optimization.expectedObjective P F (ξ 0)
  set fμ := gaussianSmoothedFun μ f
  set α : ℝ≥0 := zProxSGConstStep d ρ Δ (L : ℝ) T
  set P_out : Measure (Ω × ℕ) := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
  set x_out : Ω × ℕ → E := fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ p.2 p.1
  set xhat_out : Ω × ℕ → E := fun p ↦ TauCeti.proximalMap (compositeObj fμ r) γ (x_out p)
  set M : ℝ := 8 * max ((Δ * ρ) / ((T : ℝ) + 1))
    ((L : ℝ) * Real.sqrt ((Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1)))
  have hM_nn : 0 ≤ M :=
    mul_nonneg (by norm_num) ((by positivity : 0 ≤ (Δ * ρ) / ((T : ℝ) + 1)).trans (le_max_left _ _))
  have hα_pos : 0 < α := zProxSGConstStep_pos Module.finrank_pos hρ hΔ hL_pos T
  have hsum_pos : 0 < ∑ _ ∈ Finset.range (T + 1), (α : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.2 (Nat.succ_pos T)) (NNReal.coe_pos.2 hα_pos)
  have : IsProbabilityMeasure (zProxSGIndexMeasure (fun _ ↦ α) T) :=
    isProbabilityMeasure_zProxSGIndexMeasure hsum_pos
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 (by positivity : 0 < 2 * ρ))
  have hγρ : (γ : ℝ) * ρ < 1 := by
    change (2 * ρ)⁻¹ * ρ < 1; rw [← div_eq_inv_mul]
    have : ρ / (2 * ρ) = 1 / 2 := by field_simp [hρ.ne']
    linarith
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by linarith
  have hswc := h.isStochasticWeaklyConvex_zero
  have hf_lip : LipschitzWith L f := lipschitzWith_expectedObj_of_sq_le hswc hL
  have hfμ_wc : IsWeaklyConvex ρ fμ := hswc.isWeaklyConvex_gaussianSmoothedFun hf_lip μ
  have hfμ_cont : Continuous fμ := (hswc.contDiff_gaussianSmoothedFun_expectedObj hμ).continuous
  have hlip_prox := lipschitzWith_proximalMap_compositeObj hfμ_wc hfμ_cont.lowerSemicontinuous
    h.isClosedConvexProper_r hγ_pos hργ
  have hlip_grad := lipschitzWith_gradient_moreauEnvelope_compositeObj hfμ_wc
    hfμ_cont.lowerSemicontinuous h.isClosedConvexProper_r hγ_pos hργ
  have hm_xt : ∀ t : ℕ, Measurable (zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ t) := fun t ↦
    (measurable_zProxSGIterate hswc.measurable_uncurry h.isClosedConvexProper_r μ
      (fun _ ↦ hα_pos) x₀ U ξ t).mono (zProxSGFiltration_le h.measurable_U h.measurable_xi t) le_rfl
  have hm_xout : Measurable x_out := measurable_uncurry_of_nat hm_xt
  have hm_xhat : Measurable xhat_out := hlip_prox.continuous.measurable.comp hm_xout
  have hm_inf : Measurable (fun p : Ω × ℕ ↦
      Metric.infDist (0 : E) (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r)
        (xhat_out p))) :=
    (measurable_infDist_zero_innerFrechetSubdiff_compositeObj hfμ_wc hfμ_cont
      h.isClosedConvexProper_r).comp hm_xhat
  have hm_norm_grad : Measurable (fun p : Ω × ℕ ↦
      ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖) :=
    (hlip_grad.continuous.norm).measurable.comp hm_xout
  have hint_grad_sq : Integrable (fun p : Ω × ℕ ↦
      ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ^ 2) P_out :=
    integrable_prod_zProxSGIndexMeasure (x := zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ)
      (ψ := fun y ↦ ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) y‖ ^ 2) hsum_pos fun t _ ↦
      (memLp_two_iff_integrable_sq_norm
        (memLp_comp_lipschitz_endToEnd hlip_grad
          (h.memLp_zProxSGIterate hμ (fun _ ↦ hα_pos) x₀ t)).aestronglyMeasurable).1
        (memLp_comp_lipschitz_endToEnd hlip_grad (h.memLp_zProxSGIterate hμ (fun _ ↦ hα_pos) x₀ t))
  have hlp_norm_grad : MemLp (fun p : Ω × ℕ ↦
      ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖) 2 P_out :=
    (memLp_two_iff_integrable_sq_norm hm_norm_grad.aestronglyMeasurable).2 (by
      simpa only [Real.norm_eq_abs, sq_abs] using hint_grad_sq)
  have hsurr_sq_le := h.integral_norm_grad_moreauEnvelope_constStep_le hL hL_pos hμ hρ hΔ hmin x₀ T
    hΔ_ge
  dsimp only at hsurr_sq_le
  have hvar : 0 ≤ variance (fun p : Ω × ℕ ↦
      ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖) P_out :=
    variance_nonneg _ _
  rw [variance_eq_sub hlp_norm_grad] at hvar
  have hsurr_l1_le : ∫ p : Ω × ℕ,
      ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ∂P_out ≤ Real.sqrt M := by
    have hsq_le : (∫ p : Ω × ℕ,
        ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ∂P_out) ^ 2 ≤ M := by
      have hsub : 0 ≤ ∫ p : Ω × ℕ,
          ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ^ 2 ∂P_out -
          (∫ p : Ω × ℕ,
            ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ∂P_out) ^ 2 := by
        simpa only [Pi.pow_apply] using hvar
      linarith
    exact Real.le_sqrt_of_sq_le hsq_le
  have htrio : ∀ p : Ω × ℕ,
      ‖xhat_out p - x_out p‖ = (2 * ρ)⁻¹ *
          ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ∧
        compositeObj fμ r (xhat_out p) ≤ compositeObj fμ r (x_out p) ∧
        Metric.infDist (0 : E)
            (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r) (xhat_out p)) ≤
          ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ := fun p ↦
    hswc.moreauEnvelope_near_stationarity_gaussianSmoothed h.isClosedConvexProper_r μ hγ_pos hγρ
      (x_out p)
  have hdisp_le : ∫ p : Ω × ℕ, ‖xhat_out p - x_out p‖ ∂P_out ≤ (2 * ρ)⁻¹ * Real.sqrt M := by
    simp_rw [fun p ↦ (htrio p).1]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hsurr_l1_le (inv_nonneg.2 (by positivity : 0 ≤ 2 * ρ))
  have hint_norm_grad : Integrable (fun p : Ω × ℕ ↦
      ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖) P_out :=
    hlp_norm_grad.integrable one_le_two
  have hint_inf : Integrable (fun p : Ω × ℕ ↦
      Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r) (xhat_out p))) P_out :=
    hint_norm_grad.mono' hm_inf.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg]; exact (htrio p).2.2)
  have hinf_le : ∫ p : Ω × ℕ,
      Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r) (xhat_out p)) ∂P_out ≤
      Real.sqrt M :=
    (integral_mono hint_inf hint_norm_grad fun p ↦ (htrio p).2.2).trans hsurr_l1_le
  have hinf_sq_pt : ∀ p : Ω × ℕ,
      Metric.infDist (0 : E)
          (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r) (xhat_out p)) ^ 2 ≤
        ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ^ 2 := fun p ↦
    pow_le_pow_left₀ Metric.infDist_nonneg (htrio p).2.2 2
  have hint_inf_sq : Integrable (fun p : Ω × ℕ ↦
      Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r) (xhat_out p)) ^ 2) P_out :=
    hint_grad_sq.mono' (hm_inf.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hinf_sq_pt p)
  have hinf_sq_le : ∫ p : Ω × ℕ,
      Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r) (xhat_out p)) ^ 2 ∂P_out ≤ M :=
    (integral_mono hint_inf_sq hint_grad_sq hinf_sq_pt).trans hsurr_sq_le
  have hne_xhat : ∀ᵐ p ∂P_out, (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r)
      (xhat_out p)).Nonempty :=
    Eventually.of_forall fun p ↦
      ⟨(γ : ℝ)⁻¹ • (x_out p - xhat_out p),
        smul_sub_proximalMap_mem_innerFrechetSubdiff_compositeObj hfμ_wc
          hfμ_cont.lowerSemicontinuous h.isClosedConvexProper_r hγ_pos hργ (x_out p)⟩
  have hγ_eq : (⟨(2 * ρ)⁻¹, inv_nonneg.2 (lt_of_le_of_lt hswc.rho_nonneg
      (by linarith : ρ < 2 * ρ)).le⟩ : ℝ≥0) = γ := by ext; rfl
  have horig_l1 := hswc.integral_norm_gradient_moreauEnvelope_le hf_lip h.isClosedConvexProper_r
    (barρ := 2 * ρ) (δ := Real.sqrt M) (by linarith) hμ.le hm_xhat.aestronglyMeasurable
    hne_xhat hint_inf hinf_le
  have hδ_sq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_nn
  have horig_l2 := hswc.integral_norm_gradient_moreauEnvelope_sq_le hf_lip h.isClosedConvexProper_r
    (barρ := 2 * ρ) (δ := Real.sqrt M) (by linarith) hμ.le hm_xhat.aestronglyMeasurable hne_xhat
    hint_inf_sq (hδ_sq.symm ▸ hinf_sq_le)
  dsimp only at horig_l1 horig_l2
  rw [hγ_eq] at horig_l1 horig_l2
  have halg_l1 : (2 * ρ / (2 * ρ - ρ)) * Real.sqrt M +
      (2 * ρ) * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (d : ℝ)) / (2 * ρ - ρ)) =
      2 * Real.sqrt M + (2 * ρ) * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (d : ℝ)) / ρ) := by
    have h2 : 2 * ρ / (2 * ρ - ρ) = 2 := by field_simp [hρ.ne']; ring
    have hsub : 2 * ρ - ρ = ρ := by ring
    rw [h2, hsub]
  have halg_l2 : ((2 * ρ) ^ 2 / (2 * ρ - ρ)) *
      ((Real.sqrt M) ^ 2 / (2 * ρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (d : ℝ)) =
      4 * (M + 4 * ρ * μ * (L : ℝ) * Real.sqrt (d : ℝ)) := by
    rw [hδ_sq]; field_simp [hρ.ne']; ring
  rw [halg_l1] at horig_l1; rw [halg_l2] at horig_l2
  exact ⟨hsurr_sq_le, hdisp_le, fun p ↦ (htrio p).2.1, hinf_le, horig_l1, horig_l2⟩

/-- **Unconditional end-to-end $L^2$ original-problem convergence rate** extracted from
`IsZProxSGProcess.integral_norm_grad_moreauEnvelope_surrogate_and_orig`. -/
theorem IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_sq_of_constStep [Nontrivial E]
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ μ φ_min Δ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    (hL_pos : 0 < (L : ℝ)) (hμ : 0 < μ) (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hmin : ∀ y : E, (φ_min : EReal) ≤
      compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r y)
    (x₀ : E) (T : ℕ)
    (hΔ_ge : TauCeti.moreauEnvelope
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩ x₀ - φ_min ≤ Δ) :
    let d : ℕ := Module.finrank ℝ E
    let γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
    let f := Optimization.expectedObjective P F (ξ 0)
    let fμ := gaussianSmoothedFun μ f
    let α : ℝ≥0 := zProxSGConstStep d ρ Δ (L : ℝ) T
    let P_out : Measure (Ω × ℕ) := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
    let x_out : Ω × ℕ → E := fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ p.2 p.1
    let xhat_out : Ω × ℕ → E := fun p ↦ TauCeti.proximalMap (compositeObj fμ r) γ (x_out p)
    let M : ℝ := 8 * max ((Δ * ρ) / ((T : ℝ) + 1))
      ((L : ℝ) * Real.sqrt ((Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1)))
    ∫ p, ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) (xhat_out p)‖ ^ 2 ∂P_out ≤
      4 * (M + 4 * ρ * μ * (L : ℝ) * Real.sqrt (d : ℝ)) :=
  (h.integral_norm_grad_moreauEnvelope_surrogate_and_orig hL hL_pos hμ hρ hΔ hmin x₀ T
    hΔ_ge).2.2.2.2.2

/-- **Conditional $L^2$-to-$L^2$ surrogate-to-original transfer directly at `x_{t*}`**: under
`IsZProxSGProcess`, `∫ C(ξ 0)² ≤ L²`, `ρ < barρ`, `0 < μ`, `∀ k, 0 < α k`, `P_out`-a.e.
nonemptiness of `∂φ_μ(x_{t*})`, and `∫ infDist 0 (∂φ_μ(x_{t*}))² ≤ δ²`, the original-problem
Moreau-envelope gradient satisfies
`∫ p, ‖∇ φ^{1/barρ}(x_{t*} p)‖² ≤ (barρ² / (barρ - ρ)) * (δ² / (barρ - ρ) + 4 * μ * L * √d)`. -/
theorem IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_sq_of_infDist
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ δ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    (hρ_lt : ρ < barρ) (hμ : 0 < μ) (hα_pos : ∀ k : ℕ, 0 < α k) (x₀ : E) (T : ℕ)
    (hne : ∀ᵐ p ∂(P.prod (zProxSGIndexMeasure α T)),
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)).Nonempty)
    (hint : Integrable (fun p : Ω × ℕ ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)) ^ 2) (P.prod (zProxSGIndexMeasure α T)))
    (hδ : ∫ p : Ω × ℕ, Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)) ^ 2 ∂(P.prod (zProxSGIndexMeasure α T)) ≤
      δ ^ 2) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt).le⟩
    ∫ p : Ω × ℕ,
        ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ)
          (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)‖ ^ 2 ∂(P.prod (zProxSGIndexMeasure α T)) ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) := by
  dsimp only; have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hsum_pos : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ) :=
    lt_of_lt_of_le (NNReal.coe_pos.2 (hα_pos 0))
      (Finset.single_le_sum (fun i _ ↦ (α i).coe_nonneg) (Finset.mem_range.2 (Nat.succ_pos T)))
  have : IsProbabilityMeasure (zProxSGIndexMeasure α T) :=
    isProbabilityMeasure_zProxSGIndexMeasure hsum_pos
  have hswc := h.isStochasticWeaklyConvex_zero
  have hm_xout : Measurable (fun p : Ω × ℕ ↦ zProxSGIterate F r μ α x₀ U ξ p.2 p.1) :=
    measurable_uncurry_of_nat fun t ↦
      (measurable_zProxSGIterate hswc.measurable_uncurry h.isClosedConvexProper_r μ hα_pos x₀ U ξ
        t).mono (zProxSGFiltration_le h.measurable_U h.measurable_xi t) le_rfl
  exact hswc.integral_norm_gradient_moreauEnvelope_sq_le
    (lipschitzWith_expectedObj_of_sq_le hswc hL) h.isClosedConvexProper_r hρ_lt hμ.le
    hm_xout.aestronglyMeasurable hne hint hδ

/-- **Conditional $L^1$-to-$L^1$ surrogate-to-original transfer directly at `x_{t*}`**: under
`IsZProxSGProcess`, `∫ C(ξ 0)² ≤ L²`, `ρ < barρ`, `0 < μ`, `∀ k, 0 < α k`, `P_out`-a.e.
nonemptiness of `∂φ_μ(x_{t*})`, and `∫ infDist 0 (∂φ_μ(x_{t*})) ≤ δ`, the original-problem
Moreau-envelope gradient satisfies
`∫ p, ‖∇ φ^{1/barρ}(x_{t*} p)‖ ≤ (barρ / (barρ - ρ)) * δ + barρ * √((2 * μ * L * √d) / (barρ - ρ))`.
-/
theorem IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_le_of_infDist
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ δ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    (hρ_lt : ρ < barρ) (hμ : 0 < μ) (hα_pos : ∀ k : ℕ, 0 < α k) (x₀ : E) (T : ℕ)
    (hne : ∀ᵐ p ∂(P.prod (zProxSGIndexMeasure α T)),
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)).Nonempty)
    (hint : Integrable (fun p : Ω × ℕ ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (zProxSGIterate F r μ α x₀ U ξ p.2 p.1))) (P.prod (zProxSGIndexMeasure α T)))
    (hδ : ∫ p : Ω × ℕ, Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)) ∂(P.prod (zProxSGIndexMeasure α T)) ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt).le⟩
    ∫ p : Ω × ℕ,
        ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ)
          (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)‖ ∂(P.prod (zProxSGIndexMeasure α T)) ≤
      (barρ / (barρ - ρ)) * δ +
        barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) := by
  dsimp only; have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hsum_pos : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ) :=
    lt_of_lt_of_le (NNReal.coe_pos.2 (hα_pos 0))
      (Finset.single_le_sum (fun i _ ↦ (α i).coe_nonneg) (Finset.mem_range.2 (Nat.succ_pos T)))
  have : IsProbabilityMeasure (zProxSGIndexMeasure α T) :=
    isProbabilityMeasure_zProxSGIndexMeasure hsum_pos
  have hswc := h.isStochasticWeaklyConvex_zero
  have hm_xout : Measurable (fun p : Ω × ℕ ↦ zProxSGIterate F r μ α x₀ U ξ p.2 p.1) :=
    measurable_uncurry_of_nat fun t ↦
      (measurable_zProxSGIterate hswc.measurable_uncurry h.isClosedConvexProper_r μ hα_pos x₀ U ξ
        t).mono (zProxSGFiltration_le h.measurable_U h.measurable_xi t) le_rfl
  exact hswc.integral_norm_gradient_moreauEnvelope_le
    (lipschitzWith_expectedObj_of_sq_le hswc hL) h.isClosedConvexProper_r hρ_lt hμ.le
    hm_xout.aestronglyMeasurable hne hint hδ

end EndToEndRates

/-! ### 2. Concrete Z-ProxSG Output Counterexample to $L^1$-to-$L^2$ Transfer -/

section ZProxSGIterateCounterexample

private lemma isClosedConvexProper_half_sq_real :
    IsClosedConvexProper (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) := by
  have h0_wc : IsWeaklyConvex 1 (fun _ : ℝ ↦ (0 : ℝ)) :=
    (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))).isWeaklyConvexOn
      zero_le_one
  have h0_ccp : IsClosedConvexProper (fun _ : ℝ ↦ (0 : EReal)) := by
    have h := isClosedConvexProper_charIndicator (Set.univ_nonempty (α := ℝ)) isClosed_univ
      convex_univ
    rwa [show VariationalAnalysis.charIndicator (Set.univ : Set ℝ) = fun _ ↦ (0 : EReal) by
      ext x; simp] at h
  have h := isClosedConvexProper_compositeObj_add_quad h0_wc continuous_const.lowerSemicontinuous
    h0_ccp
  convert h using 1; ext x; simp [compositeObj_apply, Real.norm_eq_abs, sq_abs]

private lemma innerFrechetSubdiff_half_sq_real (x : ℝ) :
    VariationalAnalysis.innerFrechetSubdiff
        (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) x = {x} := by
  have h0_wc : IsWeaklyConvex 1 (fun _ : ℝ ↦ (0 : ℝ)) :=
    (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))).isWeaklyConvexOn
      zero_le_one
  have hcvx : IsWeaklyConvex 0 (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) := by
    have hc : ConvexOn ℝ Set.univ (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using isWeaklyConvex_iff.1 h0_wc
    simpa [isWeaklyConvex_iff] using hc
  ext v
  rw [mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex hcvx, mem_singleton_iff]
  simp only [zero_div, zero_mul, sub_zero, RCLike.inner_apply, conj_trivial]
  refine ⟨fun h ↦ ?_, fun hv y ↦ ?_⟩
  · have hstep := h v; nlinarith [sq_nonneg (v - x)]
  · rw [hv]; nlinarith [sq_nonneg (y - x)]

private lemma proximalMap_half_sq_real_half (x : ℝ) :
    TauCeti.proximalMap (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) (1 / 2) x =
      (2 / 3 : ℝ) * x := by
  have hr := isClosedConvexProper_half_sq_real
  have hγ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr.isProper hr.convex_epigraph
    hr.lowerSemicontinuous hγ, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe]; nlinarith [sq_nonneg (z - (2 / 3 : ℝ) * x)]

private lemma integral_threePointCounterexampleMeasure (g : ℝ → ℝ) :
    let Q : Measure ℝ :=
      ENNReal.ofReal (1 / 200) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (1 / 200) • Measure.dirac (-1 : ℝ) +
        ENNReal.ofReal (99 / 100) • Measure.dirac (0 : ℝ)
    Integrable g Q ∧
      ∫ z, g z ∂Q = (1 / 200 : ℝ) * g 1 + (1 / 200 : ℝ) * g (-1) + (99 / 100 : ℝ) * g 0 := by
  dsimp only
  have h1 : Integrable g (ENNReal.ofReal (1 / 200) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable g (ENNReal.ofReal (1 / 200) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (a := (-1 : ℝ)) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable g (ENNReal.ofReal (99 / 100) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(h1.add_measure h2).add_measure h3, ?_⟩
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 200),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 99 / 100)]

/-- **End-to-end Z-ProxSG output counterexample to $L^1$-to-$L^2$ surrogate expectation transfer**:
on `ℝ` (`finrank ℝ ℝ = 1`) with `F x z = z * x`, `r x = (1 / 2) * x ^ 2`,
`C z = max |z| (1 / 100) > 0`, `ρ = 1`, `barρ = 2`, `μ = 10⁻⁶`, `L = 1 / 9`, `T = 1`, `α = 1 / 2`,
`x₀ = 0`, `δ = 1 / 600`, and i.i.d. noise `ξ_t` distributed as
`(1 / 200) δ₁ + (1 / 200) δ₋₁ + (99 / 100) δ₀`:
1. all process, positivity, and step-size hypotheses of Algorithm `Z-ProxSG` (`IsZProxSGProcess`,
   `∀ z, 0 < C z`, `0 < L`, `∫ C(ξ 0)² = 10099 / 1000000 ≤ (1 / 9)²`,
   `LipschitzWith L (Optimization.expectedObjective P F (ξ 0))`, `0 < ρ`,
   `barρ ∈ Set.Ioc ρ (2 * ρ)`, `0 < μ`, `∀ t, 0 < α t ∧ (α t : ℝ) ≤ barρ⁻¹`, `r x₀ ≠ ⊤`) hold;
2. on `P.prod (zProxSGIndexMeasure α 1)`, the actual randomized return point `x_{t*}` satisfies
   nonemptiness of `∂φ_μ(x_{t*})` everywhere and `∫ infDist 0 (∂φ_μ(x_{t*})) = 1 / 600 = δ`;
3. yet `∫ ‖∇ φ^{1/2}(x_{t*})‖² = 1 / 1350`, strictly exceeding the paper's claimed upper bound
   `(barρ² / (barρ - ρ)) * (δ² / (barρ - ρ) + 4 * μ * L * √1) = 29 / 2250000 < 1 / 1350`. -/
theorem exists_zProxSGIterate_L1_counterexample :
    let Q : Measure ℝ :=
      ENNReal.ofReal (1 / 200) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (1 / 200) • Measure.dirac (-1 : ℝ) +
        ENNReal.ofReal (99 / 100) • Measure.dirac (0 : ℝ)
    let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian ℝ)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))
    let U : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun t ω ↦ ω.1 t
    let ξ : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun t ω ↦ ω.2 t
    let F : ℝ → ℝ → ℝ := fun x z ↦ z * x
    let r : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
    let C : ℝ → ℝ := fun z ↦ max |z| (1 / 100)
    let ρ : ℝ := 1
    let barρ : ℝ := 2
    let γ : ℝ≥0 := ⟨barρ⁻¹, by norm_num⟩
    let μ : ℝ := 1 / 1000000
    let L : ℝ≥0 := 1 / 9
    let α : ℕ → ℝ≥0 := fun _ ↦ 1 / 2
    let x₀ : ℝ := 0
    let T : ℕ := 1
    let δ : ℝ := 1 / 600
    let P_out := P.prod (zProxSGIndexMeasure α T)
    let x_out : ((ℕ → ℝ) × (ℕ → ℝ)) × ℕ → ℝ :=
      fun p ↦ zProxSGIterate F r μ α x₀ U ξ p.2 p.1
    IsProbabilityMeasure P ∧
      IsZProxSGProcess P F r ρ C U ξ ∧
      (∀ z : ℝ, 0 < C z) ∧
      0 < (L : ℝ) ∧
      ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2 ∧
      LipschitzWith L (Optimization.expectedObjective P F (ξ 0)) ∧
      0 < ρ ∧
      barρ ∈ Set.Ioc ρ (2 * ρ) ∧
      0 < μ ∧
      (∀ t : ℕ, 0 < α t ∧ (α t : ℝ) ≤ barρ⁻¹) ∧
      r x₀ ≠ ⊤ ∧
      0 < δ ∧
      IsProbabilityMeasure P_out ∧
      AEStronglyMeasurable x_out P_out ∧
      (∀ p, (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (x_out p)).Nonempty) ∧
      Integrable (fun p ↦ Metric.infDist (0 : ℝ)
        (VariationalAnalysis.innerFrechetSubdiff
          (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
          (x_out p))) P_out ∧
      ∫ p, Metric.infDist (0 : ℝ)
        (VariationalAnalysis.innerFrechetSubdiff
          (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
          (x_out p)) ∂P_out =
        δ ∧
      Integrable (fun p ↦ ‖∇ (TauCeti.moreauEnvelope
        (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ) (x_out p)‖ ^ 2) P_out ∧
      ∫ p, ‖∇ (TauCeti.moreauEnvelope
        (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ) (x_out p)‖ ^ 2 ∂P_out =
        1 / 1350 ∧
      (barρ ^ 2 / (barρ - ρ)) *
          (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ ℝ)) <
        ∫ p, ‖∇ (TauCeti.moreauEnvelope
          (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ)
          (x_out p)‖ ^ 2 ∂P_out := by
  dsimp only
  set Q : Measure ℝ :=
    ENNReal.ofReal (1 / 200) • Measure.dirac (1 : ℝ) +
      ENNReal.ofReal (1 / 200) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (99 / 100) • Measure.dirac (0 : ℝ)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  set P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian ℝ)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))
  set U : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun t ω ↦ ω.1 t
  set ξ : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun t ω ↦ ω.2 t
  set F : ℝ → ℝ → ℝ := fun x z ↦ z * x
  set r : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
  set C : ℝ → ℝ := fun z ↦ max |z| (1 / 100)
  set ρ : ℝ := 1; set barρ : ℝ := 2; set γ : ℝ≥0 := ⟨barρ⁻¹, by norm_num⟩
  set μ : ℝ := 1 / 1000000; set L : ℝ≥0 := 1 / 9; set α : ℕ → ℝ≥0 := fun _ ↦ 1 / 2
  set x₀ : ℝ := 0; set T : ℕ := 1; set δ : ℝ := 1 / 600
  set P_out := P.prod (zProxSGIndexMeasure α T)
  set x_out : ((ℕ → ℝ) × (ℕ → ℝ)) × ℕ → ℝ :=
    fun p ↦ zProxSGIterate F r μ α x₀ U ξ p.2 p.1
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hmU : ∀ t : ℕ, Measurable (U t) := fun t ↦ (measurable_pi_apply t).comp measurable_fst
  have hmξ : ∀ t : ℕ, Measurable (ξ t) := fun t ↦ (measurable_pi_apply t).comp measurable_snd
  have hU_law : ∀ t : ℕ, HasLaw (U t) (stdGaussian ℝ) P := fun t ↦ hasLaw_fst_infinitePi_prod t
  have hξ_map : ∀ t : ℕ, P.map (ξ t) = Q := fun t ↦ map_snd_infinitePi_prod t
  have hF_meas : Measurable (Function.uncurry F) := (continuous_snd.mul continuous_fst).measurable
  have hξ_ae : ∀ᵐ z ∂Q, z = 1 ∨ z = -1 ∨ z = 0 := by rw [ae_iff]; simp [Q]
  have hξ0_ae : ∀ᵐ ω ∂P, ξ 0 ω = 1 ∨ ξ 0 ω = -1 ∨ ξ 0 ω = 0 :=
    ae_of_ae_map (hmξ 0).aemeasurable (hξ_map 0 ▸ hξ_ae)
  have hexp : Optimization.expectedObjective P F (ξ 0) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x
    rw [expectedObjective_eq_integral_map (hmξ 0).aemeasurable x
        (continuous_id.mul continuous_const).measurable,
      hξ_map 0, (integral_threePointCounterexampleMeasure (fun z : ℝ ↦ z * x)).2]; ring
  have hwc : IsWeaklyConvex ρ (Optimization.expectedObjective P F (ξ 0)) := by
    rw [hexp]
    exact (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))).isWeaklyConvexOn
      (by norm_num [ρ])
  have hC_cont : Continuous C := continuous_abs.max continuous_const
  have hC_pos : ∀ z : ℝ, 0 < C z := fun z ↦
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 100) (le_max_right _ _)
  have hC_lp : MemLp C 2 (P.map (ξ 0)) := by
    rw [hξ_map 0]; refine MemLp.of_bound hC_cont.measurable.aestronglyMeasurable 1 ?_
    filter_upwards [hξ_ae] with z hz
    rcases hz with rfl | rfl | rfl <;> simp only [C, Real.norm_eq_abs] <;> norm_num
  have hF_lp : ∀ x : ℝ, MemLp (fun ω ↦ F x (ξ 0 ω)) 2 P := fun x ↦ by
    refine MemLp.of_bound
      (hF_meas.comp (measurable_const.prodMk (hmξ 0))).aestronglyMeasurable |x| ?_
    filter_upwards [hξ0_ae] with ω hω; rcases hω with h1 | h1 | h1 <;> simp [F, h1]
  have hswc : IsStochasticWeaklyConvex P F (ξ 0) ρ C :=
    ⟨hF_meas, (hmξ 0).aemeasurable, hF_lp, by norm_num [ρ], hwc, hC_lp,
      Eventually.of_forall fun z x₁ x₂ ↦ by
        simp only [F, Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)⟩
  have hproc : IsZProxSGProcess P F r ρ C U ξ :=
    isZProxSGProcess_infinitePi hswc isClosedConvexProper_half_sq_real
  have hC_sq_eq : ∫ ω, C (ξ 0 ω) ^ 2 ∂P = 10099 / 1000000 := by
    have hmap_int := integral_map (hmξ 0).aemeasurable
      (hC_cont.pow 2).measurable.aestronglyMeasurable (μ := P)
    change ∫ z, C z ^ 2 ∂(P.map (ξ 0)) = ∫ ω, C (ξ 0 ω) ^ 2 ∂P at hmap_int
    rw [← hmap_int, hξ_map 0, (integral_threePointCounterexampleMeasure (fun z : ℝ ↦ C z ^ 2)).2]
    simp only [C]; norm_num
  have hC_sq : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2 := by rw [hC_sq_eq]; norm_num [L]
  have hf_lip : LipschitzWith L (Optimization.expectedObjective P F (ξ 0)) := by
    rw [hexp]; exact LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp only [dist_self]; positivity
  have hα_bd : ∀ t : ℕ, 0 < α t ∧ (α t : ℝ) ≤ barρ⁻¹ := fun _ ↦
    ⟨by norm_num [α], by norm_num [α, barρ]⟩
  have hsum_pos : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ) := by norm_num [T, α]
  have hPout_prob : IsProbabilityMeasure P_out := by
    have : IsProbabilityMeasure (zProxSGIndexMeasure α T) :=
      isProbabilityMeasure_zProxSGIndexMeasure hsum_pos
    exact Measure.prod.instIsProbabilityMeasure P (zProxSGIndexMeasure α T)
  have hm_xout : Measurable x_out := measurable_uncurry_of_nat fun t ↦
    (measurable_zProxSGIterate hF_meas isClosedConvexProper_half_sq_real μ
      (fun k ↦ (hα_bd k).1) x₀ U ξ t).mono (zProxSGFiltration_le hmU hmξ t) le_rfl
  have hsmooth :
      gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0)) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x; rw [hexp, gaussianSmoothedFun_const]
  have hcomp_eq : compositeObj (Optimization.expectedObjective P F (ξ 0)) r = r := by
    ext x; simp [compositeObj_apply, hexp]
  have hcomp_smooth_eq :
      compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r = r := by
    ext x; simp [compositeObj_apply, hsmooth]
  have hsubdiff : ∀ x : ℝ, VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r) x =
      {x} := fun x ↦ by
    rw [hcomp_smooth_eq]; exact innerFrechetSubdiff_half_sq_real x
  have hinfDist : ∀ x : ℝ, Metric.infDist (0 : ℝ)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r) x) =
      |x| := fun x ↦ by
    rw [hsubdiff x, Metric.infDist_singleton, Real.dist_eq, zero_sub, abs_neg]
  have hgrad_eval : ∀ x : ℝ,
      ∇ (TauCeti.moreauEnvelope
        (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ) x =
        (2 / 3 : ℝ) * x := by
    intro x
    have hγ_pos : 0 < γ := NNReal.coe_pos.1 (by change (0 : ℝ) < (2 : ℝ)⁻¹; norm_num)
    have hργ : 0 < 1 - ρ * (γ : ℝ) := by change 0 < 1 - 1 * (2 : ℝ)⁻¹; norm_num
    rw [gradient_moreauEnvelope_compositeObj hwc hf_lip.continuous.lowerSemicontinuous
      isClosedConvexProper_half_sq_real hγ_pos hργ x, hcomp_eq]
    have hγ_eq : γ = (1 / 2 : ℝ≥0) :=
      NNReal.eq (by change (2 : ℝ)⁻¹ = ((1 / 2 : ℝ≥0) : ℝ); norm_num)
    rw [hγ_eq, proximalMap_half_sq_real_half x]
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe, smul_eq_mul]; ring
  have hx0_eval : ∀ ω, zProxSGIterate F r μ α x₀ U ξ 0 ω = 0 := fun _ ↦ rfl
  have hx1_eval : ∀ ω, zProxSGIterate F r μ α x₀ U ξ 1 ω = -(1 / 3 : ℝ) * ξ 0 ω * (U 0 ω) ^ 2 :=
    fun ω ↦ by
      rw [zProxSGIterate_succ, hx0_eval, zProxSGStep_apply, zProxSGEst_apply]
      have hμ_ne : μ ≠ 0 := by norm_num [μ]
      have hα_val : (α 0 : ℝ) = 1 / 2 := by norm_num [α]
      have hα_nn : α 0 = 1 / 2 := rfl
      have hest : μ⁻¹ • (F (x₀ + μ • U 0 ω) (ξ 0 ω) - F x₀ (ξ 0 ω)) • U 0 ω =
          ξ 0 ω * (U 0 ω) ^ 2 := by
        simp only [F, x₀, zero_add, mul_zero, sub_zero, smul_eq_mul]; field_simp [hμ_ne]
      rw [hest, hα_nn, proximalMap_half_sq_real_half, hα_val, smul_eq_mul]; ring
  have hU_sq_int : Integrable (fun ω ↦ (U 0 ω) ^ 2) P := by
    have h1 := integrable_pow_norm_stdGaussian (E := ℝ) 2
    rw [← (hU_law 0).map_eq, integrable_map_measure (by fun_prop) (hmU 0).aemeasurable] at h1
    exact h1.congr (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  have hU_sq_val : ∫ ω, (U 0 ω) ^ 2 ∂P = 1 := by
    have h1 := integral_norm_sq_stdGaussian (E := ℝ)
    rw [← (hU_law 0).map_eq, integral_map (hmU 0).aemeasurable (by fun_prop),
      Module.finrank_self] at h1
    simpa only [Function.comp_apply, Real.norm_eq_abs, sq_abs, Nat.cast_one] using h1
  have hU_pow4_int : Integrable (fun ω ↦ (U 0 ω) ^ 4) P := by
    have h1 := integrable_pow_norm_stdGaussian (E := ℝ) 4
    rw [← (hU_law 0).map_eq, integrable_map_measure (by fun_prop) (hmU 0).aemeasurable] at h1
    exact h1.congr (Eventually.of_forall fun ω ↦ by
      change |U 0 ω| ^ 4 = U 0 ω ^ 4
      rw [show |U 0 ω| ^ 4 = (|U 0 ω| ^ 2) ^ 2 by ring, sq_abs]; ring)
  have hU_pow4_val : ∫ ω, (U 0 ω) ^ 4 ∂P = 3 := by
    have h1 := integral_norm_pow_four_stdGaussian (E := ℝ)
    rw [← (hU_law 0).map_eq, integral_map (hmU 0).aemeasurable (by fun_prop),
      Module.finrank_self] at h1
    have h1' : ∫ ω, (U 0 ω) ^ 4 ∂P = (1 : ℝ) ^ 2 + 2 * (1 : ℝ) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, Nat.cast_one,
        show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
          intro x; rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring] using h1
    norm_num at h1'; exact h1'
  have hξ_abs_int : Integrable (fun ω ↦ |ξ 0 ω|) P := by
    have h1 : Integrable (fun z : ℝ ↦ |z|) Q :=
      (integral_threePointCounterexampleMeasure (fun z : ℝ ↦ |z|)).1
    rwa [← hξ_map 0, integrable_map_measure continuous_abs.measurable.aestronglyMeasurable
      (hmξ 0).aemeasurable] at h1
  have hξ_abs_val : ∫ ω, |ξ 0 ω| ∂P = 1 / 100 := by
    have hmap := integral_map (hmξ 0).aemeasurable
      continuous_abs.measurable.aestronglyMeasurable (μ := P)
    change ∫ z, |z| ∂(P.map (ξ 0)) = ∫ ω, |ξ 0 ω| ∂P at hmap
    rw [← hmap, hξ_map 0, (integral_threePointCounterexampleMeasure (fun z : ℝ ↦ |z|)).2]; norm_num
  have hξ_sq_int : Integrable (fun ω ↦ (ξ 0 ω) ^ 2) P := by
    have h1 : Integrable (fun z : ℝ ↦ z ^ 2) Q :=
      (integral_threePointCounterexampleMeasure (fun z : ℝ ↦ z ^ 2)).1
    rwa [← hξ_map 0, integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
      (hmξ 0).aemeasurable] at h1
  have hξ_sq_val : ∫ ω, (ξ 0 ω) ^ 2 ∂P = 1 / 100 := by
    have hmap := integral_map (hmξ 0).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable (μ := P)
    change ∫ z, z ^ 2 ∂(P.map (ξ 0)) = ∫ ω, (ξ 0 ω) ^ 2 ∂P at hmap
    rw [← hmap, hξ_map 0, (integral_threePointCounterexampleMeasure (fun z : ℝ ↦ z ^ 2)).2]
    norm_num
  have hindep_abs : IndepFun (fun ω ↦ |ξ 0 ω|) (fun ω ↦ (U 0 ω) ^ 2) P :=
    (hproc.indepFun_U_xi 0).symm.comp continuous_abs.measurable (continuous_pow 2).measurable
  have hindep_sq : IndepFun (fun ω ↦ (ξ 0 ω) ^ 2) (fun ω ↦ (U 0 ω) ^ 4) P :=
    (hproc.indepFun_U_xi 0).symm.comp (continuous_pow 2).measurable (continuous_pow 4).measurable
  have hint_t : ∀ t ∈ Finset.range (T + 1),
      Integrable (fun ω ↦ |zProxSGIterate F r μ α x₀ U ξ t ω|) P := fun t ht ↦ by
    rcases (by simp [T] at ht; omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp only [hx0_eval, abs_zero]; exact integrable_zero _ _ _
    · have heq : (fun ω ↦ |zProxSGIterate F r μ α x₀ U ξ 1 ω|) =
          fun ω ↦ (1 / 3 : ℝ) * (|ξ 0 ω| * (U 0 ω) ^ 2) := funext fun ω ↦ by
        rw [hx1_eval, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
          abs_of_nonneg (sq_nonneg (U 0 ω))]; ring
      rw [heq]; exact (hindep_abs.integrable_mul hξ_abs_int hU_sq_int).const_mul _
  have hint_grad_t : ∀ t ∈ Finset.range (T + 1),
      Integrable (fun ω ↦ ‖∇ (TauCeti.moreauEnvelope
        (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ)
          (zProxSGIterate F r μ α x₀ U ξ t ω)‖ ^ 2) P := fun t ht ↦ by
    rcases (by simp [T] at ht; omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp only [hx0_eval, hgrad_eval, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact integrable_zero _ _ _
    · have heq : (fun ω ↦ ‖∇ (TauCeti.moreauEnvelope
          (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ)
            (zProxSGIterate F r μ α x₀ U ξ 1 ω)‖ ^ 2) =
          fun ω ↦ (4 / 81 : ℝ) * ((ξ 0 ω) ^ 2 * (U 0 ω) ^ 4) := funext fun ω ↦ by
        rw [hx1_eval, hgrad_eval, Real.norm_eq_abs, sq_abs]; ring
      rw [heq]; exact (hindep_sq.integrable_mul hξ_sq_int hU_pow4_int).const_mul _
  have hint_inf_prod : Integrable (fun p ↦ Metric.infDist (0 : ℝ)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (x_out p))) P_out := by
    simp_rw [hinfDist]; exact integrable_prod_zProxSGIndexMeasure hsum_pos hint_t
  have hint_grad_prod : Integrable (fun p ↦ ‖∇ (TauCeti.moreauEnvelope
      (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ) (x_out p)‖ ^ 2) P_out :=
    integrable_prod_zProxSGIndexMeasure (x := zProxSGIterate F r μ α x₀ U ξ)
      (ψ := fun y : ℝ ↦ ‖∇ (TauCeti.moreauEnvelope
        (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ) y‖ ^ 2)
      hsum_pos hint_grad_t
  have hw0 : zProxSGWeight α T 0 = 1 / 2 := by rw [zProxSGWeight_apply]; norm_num [T, α]
  have hw1 : zProxSGWeight α T 1 = 1 / 2 := by rw [zProxSGWeight_apply]; norm_num [T, α]
  have hinf_eq : ∫ p, Metric.infDist (0 : ℝ)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        (x_out p)) ∂P_out = δ := by
    simp_rw [hinfDist]
    rw [integral_prod_zProxSGIndexMeasure_eq_sum (ψ := fun x : ℝ ↦ |x|) hsum_pos hint_t,
      show T + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, hw0, hw1]
    simp only [smul_eq_mul, hx0_eval, abs_zero, integral_zero, mul_zero, zero_add]
    have h1 : ∫ ω, |zProxSGIterate F r μ α x₀ U ξ 1 ω| ∂P =
        (1 / 3 : ℝ) * ((∫ ω, |ξ 0 ω| ∂P) * ∫ ω, (U 0 ω) ^ 2 ∂P) := by
      have heq : (fun ω ↦ |zProxSGIterate F r μ α x₀ U ξ 1 ω|) =
          fun ω ↦ (1 / 3 : ℝ) * (|ξ 0 ω| * (U 0 ω) ^ 2) := funext fun ω ↦ by
        rw [hx1_eval, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
          abs_of_nonneg (sq_nonneg (U 0 ω))]; ring
      rw [heq, integral_const_mul]
      change (1 / 3 : ℝ) * ∫ ω, ((fun ω ↦ |ξ 0 ω|) * (fun ω ↦ (U 0 ω) ^ 2)) ω ∂P = _
      rw [hindep_abs.integral_mul_eq_mul_integral
        hξ_abs_int.aestronglyMeasurable hU_sq_int.aestronglyMeasurable]
    rw [h1, hξ_abs_val, hU_sq_val]; norm_num [δ]
  have hgrad_sq_eq : ∫ p, ‖∇ (TauCeti.moreauEnvelope
      (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ)
      (x_out p)‖ ^ 2 ∂P_out = 1 / 1350 := by
    rw [integral_prod_zProxSGIndexMeasure_eq_sum (ψ := fun x : ℝ ↦
        ‖∇ (TauCeti.moreauEnvelope
          (compositeObj (Optimization.expectedObjective P F (ξ 0)) r) γ) x‖ ^ 2)
      hsum_pos hint_grad_t,
      show T + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, hw0, hw1]
    simp only [smul_eq_mul, hx0_eval, hgrad_eval, mul_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, zero_add]
    have h1 : ∫ ω, ‖(2 / 3 : ℝ) * zProxSGIterate F r μ α x₀ U ξ 1 ω‖ ^ 2 ∂P =
        (4 / 81 : ℝ) * ((∫ ω, (ξ 0 ω) ^ 2 ∂P) * ∫ ω, (U 0 ω) ^ 4 ∂P) := by
      have heq : (fun ω ↦ ‖(2 / 3 : ℝ) * zProxSGIterate F r μ α x₀ U ξ 1 ω‖ ^ 2) =
          fun ω ↦ (4 / 81 : ℝ) * ((ξ 0 ω) ^ 2 * (U 0 ω) ^ 4) := funext fun ω ↦ by
        rw [hx1_eval, Real.norm_eq_abs, sq_abs]; ring
      rw [heq, integral_const_mul]
      change (4 / 81 : ℝ) * ∫ ω, ((fun ω ↦ (ξ 0 ω) ^ 2) * (fun ω ↦ (U 0 ω) ^ 4)) ω ∂P = _
      rw [hindep_sq.integral_mul_eq_mul_integral
        hξ_sq_int.aestronglyMeasurable hU_pow4_int.aestronglyMeasurable]
    rw [h1, hξ_sq_val, hU_pow4_val]; norm_num
  refine ⟨hP_prob, hproc, hC_pos, by norm_num [L], hC_sq, hf_lip, by norm_num [ρ],
    ⟨by norm_num [ρ, barρ], by norm_num [ρ, barρ]⟩,
    by norm_num [μ], hα_bd, EReal.coe_ne_top _, by norm_num [δ],
    hPout_prob, hm_xout.aestronglyMeasurable,
    fun p ↦ by rw [hsubdiff (x_out p)]; exact singleton_nonempty _,
    hint_inf_prod, hinf_eq, hint_grad_prod, hgrad_sq_eq, ?_⟩
  rw [hgrad_sq_eq, Module.finrank_self]; norm_num [ρ, barρ, L, μ, δ]

end ZProxSGIterateCounterexample

end Papers.arxiv_2205_01633

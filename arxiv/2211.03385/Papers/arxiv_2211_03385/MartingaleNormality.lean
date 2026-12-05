module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Badreau, Frédéric Proïa, "Consistency
   and asymptotic normality in a class of nearly unstable processes", arXiv:2211.03385,
   https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2211_03385.MartingaleCLT

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Multivariate Cramér–Wold Martingale CLT and Moment Bounds for Nearly Unstable AR(p)

This module develops the multivariate Cramér–Wold martingale central limit theorem
`M_n / √n = V_n^{1/2} P_n⁻¹ (Z_n / √n) e_p → 𝒩_p(0, σ² H)` (`\label{CvgMart}`, eq. `(3.23)`)
under real limit eigenvalues of `A`, together with `L²(P)` variance bounds for weighted martingale
sums and measurability of the multivariate OLS estimator from Section 3.4 of Marie Badreau and
Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly unstable processes*
(`arXiv:2211.03385v2`).

## Main declarations

* `arRenormMartVec`, `tendstoInDistribution_arRenormMartVec_realSpectrum`: standardized
  renormalized martingale vector `M_n / √n` and its multivariate Cramér–Wold convergence in
  distribution to `𝒩_p(0, σ² H)` under real limit spectrum (`\label{CvgMart}`, eq. `(3.23)`).

## Source correspondence

* Section 3.4 (`\label{CvgMart}`, eq. `(3.23)`): `arRenormMartVec`,
  `tendstoInDistribution_arRenormMartVec_realSpectrum`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

/-! ### 1. Probability and `L²(P)` Moment Helpers -/

section ProbabilityHelpers

theorem tendsto_measureReal_const_mul_continuous_sub_ge {E Ω : Type*}
    [PseudoMetricSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {cSeq : ℕ → ℝ} {r : ℝ} (hc : Tendsto cSeq atTop (𝓝 r))
    {X : ℕ → Ω → E} {x₀ : E}
    (hX : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n ↦ P.real {ω | ε' ≤ dist (X n ω) x₀}) atTop (𝓝 0))
    {f : E → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ |cSeq n * f (X n ω) - r * f x₀|}) atTop (𝓝 0) := by
  let K : ℝ := |r| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hc_bdd : ∀ᶠ n in atTop, |cSeq n| ≤ K := by
    have hnorm := (hc.norm).eventually
      (gt_mem_nhds (by simp [Real.norm_eq_abs]) :
        ∀ᶠ x : ℝ in 𝓝 ‖r‖, x < |r| + 1)
    filter_upwards [hnorm] with n hn using by simpa [Real.norm_eq_abs] using hn.le
  have hc_x₀ : ∀ᶠ n in atTop, |(cSeq n - r) * f x₀| < δ / 2 := by
    have hlim : Tendsto (fun n ↦ |(cSeq n - r) * f x₀|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (cSeq n - r) * f x₀) atTop (𝓝 ((r - r) * f x₀)) :=
        (hc.sub tendsto_const_nhds).mul_const (f x₀)
      simpa using h0.norm
    exact hlim.eventually (gt_mem_nhds (half_pos hδ) : ∀ᶠ x : ℝ in 𝓝 0, x < δ / 2)
  obtain ⟨γ, hγ_pos, hγ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x₀))
    (δ / (2 * K)) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hX hγ_pos)
  filter_upwards [hc_bdd, hc_x₀] with n hnK hnx₀
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hfx : |f (X n ω) - f x₀| < δ / (2 * K) := by
    simpa [Real.dist_eq] using hγ hlt
  have hsplit : cSeq n * f (X n ω) - r * f x₀ =
      cSeq n * (f (X n ω) - f x₀) + (cSeq n - r) * f x₀ := by ring
  have h1 : |cSeq n * (f (X n ω) - f x₀)| ≤ K * |f (X n ω) - f x₀| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hnK (abs_nonneg _)
  have h2 : K * |f (X n ω) - f x₀| < δ / 2 := by
    have := (mul_lt_mul_iff_of_pos_left hK).mpr hfx
    have hKeq : K * (δ / (2 * K)) = δ / 2 := by field_simp [hK.ne']
    rwa [hKeq] at this
  have htri : |cSeq n * f (X n ω) - r * f x₀| ≤
      |cSeq n * (f (X n ω) - f x₀)| + |(cSeq n - r) * f x₀| := by
    rw [hsplit]; exact abs_add_le _ _
  linarith

theorem tendsto_measureReal_mul_abs_zero_of_l2_bdd {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → ℝ}
    (hA : ∀ {ε' : ℝ}, 0 < ε' → Tendsto (fun n ↦ P.real {ω | ε' ≤ |A n ω|}) atTop (𝓝 0))
    {V : ℕ → Ω → ℝ}
    {N₀ : ℕ} {B : ℝ} (hB : 0 < B)
    (hV_int : ∀ n > N₀, Integrable (fun ω ↦ (V n ω) ^ 2) P)
    (hV_l2 : ∀ n > N₀, ∫ ω, (V n ω) ^ 2 ∂P ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ |A n ω * V n ω|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := Real.sqrt (2 * B / ε) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hK2 : 2 * B / ε < K ^ 2 := by
    have hsq : Real.sqrt (2 * B / ε) ^ 2 = 2 * B / ε := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 * B / ε)]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hA (div_pos hδ hK)).eventually (gt_mem_nhds (half_pos hε) : ∀ᶠ x : ℝ in 𝓝 0, x < ε / 2))
  refine ⟨max (N₀ + 1) N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hn0 : N₀ < n := Nat.lt_of_succ_le ((le_max_left _ _).trans hn)
  have hn1 : N₁ ≤ n := (le_max_right _ _).trans hn
  let S₁ : Set Ω := {ω | δ / K ≤ |A n ω|}
  let S₂ : Set Ω := {ω | K ^ 2 ≤ (V n ω) ^ 2}
  have hsub : {ω | δ ≤ |A n ω * V n ω|} ⊆ S₁ ∪ S₂ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : |A n ω| < δ / K := lt_of_not_ge hnot.1
    have h2 : (V n ω) ^ 2 < K ^ 2 := lt_of_not_ge hnot.2
    have hV_lt : |V n ω| < K := by nlinarith [abs_nonneg (V n ω), sq_abs (V n ω)]
    have hprod : |A n ω| * |V n ω| < (δ / K) * K :=
      mul_lt_mul'' h1 hV_lt (abs_nonneg _) (abs_nonneg _)
    have hKeq : (δ / K) * K = δ := div_mul_cancel₀ δ hK.ne'
    rw [abs_mul] at hω
    linarith
  have hS1 : P.real S₁ < ε / 2 := hN₁ n hn1
  have hS2 : P.real S₂ < ε / 2 := by
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (hV_int n hn0) (K ^ 2)
    have hS2_le : P.real S₂ ≤ B / K ^ 2 := by
      rw [measureReal_def]
      exact (le_div_iff₀' (sq_pos_of_pos hK)).mpr (hmark.trans (hV_l2 n hn0))
    have hB_div : B / K ^ 2 < ε / 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hK)]
      have := (div_lt_iff₀' hε).mp hK2
      linarith
    exact hS2_le.trans_lt hB_div
  exact ((measureReal_mono hsub (h₂ := measure_ne_top P _)).trans
    (measureReal_union_le S₁ S₂)).trans_lt (by linarith)

theorem integral_arWeightedMartSum_sq_eq {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    (w : ℕ → Fin p → ℝ) (θSeq : ℕ → Fin p → ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (arWeightedMartSum w θSeq Φ₀ ε n ω) ^ 2) P ∧
      ∫ ω, (arWeightedMartSum w θSeq Φ₀ ε n ω) ^ 2 ∂P =
        (n : ℝ)⁻¹ * σSq * ∑ k ∈ Finset.range n,
          ∫ ω, (arWeightedStateProj w θSeq Φ₀ ε n k ω) ^ 2 ∂P := by
  have hmda := isMartingaleDiffArray_iff.mp
    (isMartingaleDiffArray_arWeightedMartDiff hNoise w θSeq) n
  have hmem : ∀ j ∈ Finset.range n,
      MemLp (arWeightedMartDiff w θSeq Φ₀ ε n j) 2 P := fun j _ ↦
    memLp_two_arWeightedMartDiff hNoise w θSeq n j
  have h_orth_lt : ∀ j l, j ∈ Finset.range n → l ∈ Finset.range n → j < l →
      ∫ ω, arWeightedMartDiff w θSeq Φ₀ ε n j ω * arWeightedMartDiff w θSeq Φ₀ ε n l ω ∂P = 0 := by
    intro j l hj hl hlt
    obtain ⟨hsm_j_succ, _, _, _⟩ := hmda j (Finset.mem_range.mp hj)
    obtain ⟨_, _, hint_l, hcond0⟩ := hmda l (Finset.mem_range.mp hl)
    have hsub : arFiltration Φ₀ ε n (j + 1) ≤ arFiltration Φ₀ ε n l :=
      (arFiltration Φ₀ ε n).mono (Nat.succ_le_of_lt hlt)
    have hsm_j : StronglyMeasurable[arFiltration Φ₀ ε n l]
        (arWeightedMartDiff w θSeq Φ₀ ε n j) :=
      hsm_j_succ.mono hsub
    have hint_prod : Integrable (fun ω ↦
        arWeightedMartDiff w θSeq Φ₀ ε n j ω * arWeightedMartDiff w θSeq Φ₀ ε n l ω) P :=
      (hmem j hj).integrable_mul (hmem l hl)
    rw [← integral_condExp ((arFiltration Φ₀ ε n).le l)]
    have hpull :
        P[(fun ω ↦ arWeightedMartDiff w θSeq Φ₀ ε n j ω * arWeightedMartDiff w θSeq Φ₀ ε n l ω) |
          arFiltration Φ₀ ε n l] =ᵐ[P]
        fun ω ↦ arWeightedMartDiff w θSeq Φ₀ ε n j ω *
          (P[arWeightedMartDiff w θSeq Φ₀ ε n l | arFiltration Φ₀ ε n l] ω) :=
      condExp_mul_of_stronglyMeasurable_left hsm_j hint_prod hint_l
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, hcond0] with ω h1 h2
    simp [h1, h2]
  have h_orth : ∀ j l, j ∈ Finset.range n → l ∈ Finset.range n → j ≠ l →
      ∫ ω, arWeightedMartDiff w θSeq Φ₀ ε n j ω * arWeightedMartDiff w θSeq Φ₀ ε n l ω ∂P = 0 := by
    intro j l hj hl hjl
    rcases lt_trichotomy j l with hlt | rfl | hgt
    · exact h_orth_lt j l hj hl hlt
    · exact (hjl rfl).elim
    · simpa only [mul_comm] using h_orth_lt l j hl hj hgt
  have hint_sq : Integrable (fun ω ↦ (arWeightedMartSum w θSeq Φ₀ ε n ω) ^ 2) P := by
    have hsum_eq :
        (fun ω ↦ ∑ j ∈ Finset.range n, arWeightedMartDiff w θSeq Φ₀ ε n j ω) =
        ∑ j ∈ Finset.range n, arWeightedMartDiff w θSeq Φ₀ ε n j := by
      ext ω; simp
    have hsum_mem :
        MemLp (fun ω ↦ ∑ j ∈ Finset.range n, arWeightedMartDiff w θSeq Φ₀ ε n j ω) 2 P := by
      rw [hsum_eq]; exact memLp_finsetSum' (Finset.range n) hmem
    have hsum_id : arWeightedMartSum w θSeq Φ₀ ε n =
        fun ω ↦ ∑ j ∈ Finset.range n, arWeightedMartDiff w θSeq Φ₀ ε n j ω := by
      ext ω; exact arWeightedMartSum_def w θSeq Φ₀ ε n ω
    rw [hsum_id]
    exact (memLp_two_iff_integrable_sq hsum_mem.aestronglyMeasurable).mp hsum_mem
  refine ⟨hint_sq, ?_⟩
  have hexp :
      (fun ω ↦ (arWeightedMartSum w θSeq Φ₀ ε n ω) ^ 2) =
      fun ω ↦ ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
        arWeightedMartDiff w θSeq Φ₀ ε n j ω * arWeightedMartDiff w θSeq Φ₀ ε n l ω := by
    ext ω
    rw [arWeightedMartSum_def]
    simp only [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum (Finset.range n)
      (f := fun j ω ↦ ∑ l ∈ Finset.range n,
        arWeightedMartDiff w θSeq Φ₀ ε n j ω * arWeightedMartDiff w θSeq Φ₀ ε n l ω)
      fun j hj ↦ integrable_finsetSum (Finset.range n) fun l hl ↦
        (hmem j hj).integrable_mul (hmem l hl)]
  have hdiag :
      (∑ j ∈ Finset.range n, ∫ ω, ∑ l ∈ Finset.range n,
        arWeightedMartDiff w θSeq Φ₀ ε n j ω * arWeightedMartDiff w θSeq Φ₀ ε n l ω ∂P) =
      ∑ j ∈ Finset.range n, ∫ ω, (arWeightedMartDiff w θSeq Φ₀ ε n j ω) ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum (Finset.range n)
        (f := fun l ω ↦ arWeightedMartDiff w θSeq Φ₀ ε n j ω * arWeightedMartDiff w θSeq Φ₀ ε n l ω)
        fun l hl ↦ (hmem j hj).integrable_mul (hmem l hl), Finset.sum_eq_single j]
    · simp only [sq]
    · intro l hl hlj; exact h_orth j l hj hl hlj.symm
    · intro hmemj; exact (hmemj hj).elim
  rw [hdiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hcond_sq := condExp_sq_arWeightedMartDiff_ae_eq hNoise w θSeq n j
  rw [← integral_condExp ((arFiltration Φ₀ ε n).le j), integral_congr_ae hcond_sq,
    integral_const_mul, integral_const_mul]
  ring

theorem integral_arWeightedStateProj_sq_le {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    (w : ℕ → Fin p → ℝ) (θSeq : ℕ → Fin p → ℝ) (n k : ℕ)
    {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m)
    (hw_bound : ∀ m ≤ k,
      ‖WithLp.toLp 2 ((arCompanion (θSeq n) ^ m)ᵀ.mulVec (w n))‖ ≤ g m) :
    ∫ ω, (arWeightedStateProj w θSeq Φ₀ ε n k ω) ^ 2 ∂P ≤
      2 * (g k) ^ 2 * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P +
        2 * σSq * ∑ l ∈ Finset.range k, (g (k - 1 - l)) ^ 2 := by
  let A : Matrix (Fin p) (Fin p) ℝ := arCompanion (θSeq n)
  let u₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 ((A ^ k)ᵀ.mulVec (w n))
  let u_l : ℕ → EuclideanSpace ℝ (Fin p) :=
    fun l ↦ WithLp.toLp 2 ((A ^ (k - 1 - l))ᵀ.mulVec (w n))
  have hproj_eq : ∀ ω,
      arWeightedStateProj w θSeq Φ₀ ε n k ω =
        ⟪u₀, WithLp.toLp 2 (Φ₀ n ω)⟫ +
          ∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω := by
    intro ω
    have hstate := varStateArray_eq_pow_add_sum
      (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω
    rw [arWeightedStateProj_def]
    simp only [hstate, Pi.add_apply, Finset.sum_apply, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · simp only [u₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by dsimp [A]; ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_range_reflect
        (fun j ↦ ∑ x : Fin p, w n x * ((arCompanion (θSeq n) ^ j).mulVec
          (arNoiseVec p ε (k - j) ω) x)) k]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hkl : l < k := Finset.mem_range.mp hl
      have hsub_eq : k - (k - 1 - l) = l + 1 := by omega
      simp only [u_l, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
        arNoiseVec_apply, Finset.sum_mul, hsub_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte]; dsimp [A]; ring
      · intro b _ hb0; simp [hb0]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  have hsum_mem : MemLp (fun ω ↦ ∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω) 2 P := by
    have heq_f : (fun ω ↦ ∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω) =
        ∑ l ∈ Finset.range k, fun ω ↦ (u_l l).ofLp 0 * ε (l + 1) ω := by ext ω; simp
    rw [heq_f]
    exact memLp_finsetSum' (Finset.range k) fun l _ ↦
      (hNoise.memLp_noise_succ l).const_mul ((u_l l).ofLp 0)
  have hsum_sq_int :
      Integrable (fun ω ↦ (∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hsum_mem.aestronglyMeasurable).mp hsum_mem
  have hsum_sq_eq :
      ∫ ω, (∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω) ^ 2 ∂P =
        σSq * ∑ l ∈ Finset.range k, ((u_l l).ofLp 0) ^ 2 := by
    have hexp :
        (fun ω ↦ (∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω) ^ 2) =
        fun ω ↦ ∑ l ∈ Finset.range k, ∑ m ∈ Finset.range k,
          ((u_l l).ofLp 0 * (u_l m).ofLp 0) * (ε (l + 1) ω * ε (m + 1) ω) := by
      ext ω; simp only [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, integral_finsetSum (Finset.range k)
        (f := fun l ω ↦ ∑ m ∈ Finset.range k,
          ((u_l l).ofLp 0 * (u_l m).ofLp 0) * (ε (l + 1) ω * ε (m + 1) ω))
        fun l _ ↦ integrable_finsetSum (Finset.range k) fun m _ ↦
          ((hNoise.memLp_noise_succ l).integrable_mul (hNoise.memLp_noise_succ m)).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [integral_finsetSum (Finset.range k)
        (f := fun m ω ↦
          ((u_l l).ofLp 0 * (u_l m).ofLp 0) * (ε (l + 1) ω * ε (m + 1) ω))
        fun m _ ↦ ((hNoise.memLp_noise_succ l).integrable_mul
          (hNoise.memLp_noise_succ m)).const_mul _,
      Finset.sum_eq_single l]
    · rw [integral_const_mul]
      simp only [← sq, hNoise.integral_sq_noise_succ l]
      ring
    · intro m _ hml
      have hind := (hNoise.indep_noise.indepFun hml).symm
      rw [integral_const_mul,
        hind.integral_fun_mul_eq_mul_integral
          (hNoise.integrable_noise_succ l).aestronglyMeasurable
          (hNoise.integrable_noise_succ m).aestronglyMeasurable,
        hNoise.integral_noise_succ l, zero_mul, mul_zero]
    · intro hmem; exact (hmem hl).elim
  have hinit_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2) P := by
    simpa using (hNoise.memLp_init n).integrable_norm_rpow (by norm_num) (by simp)
  have hint_proj : Integrable (fun ω ↦ (arWeightedStateProj w θSeq Φ₀ ε n k ω) ^ 2) P := by
    refine ((hinit_int.const_mul (2 * (g k) ^ 2)).add (hsum_sq_int.const_mul 2)).mono'
      ((stronglyMeasurable_arWeightedStateProj hNoise w θSeq n k).mono
        ((arFiltration Φ₀ ε n).le k) |>.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), hproj_eq]
    have hcs : ⟪u₀, WithLp.toLp 2 (Φ₀ n ω)⟫ ^ 2 ≤ (g k) ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by
      calc ⟪u₀, WithLp.toLp 2 (Φ₀ n ω)⟫ ^ 2
          ≤ (‖u₀‖ * ‖WithLp.toLp 2 (Φ₀ n ω)‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact abs_real_inner_le_norm _ _)
        _ ≤ (g k * ‖WithLp.toLp 2 (Φ₀ n ω)‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hw_bound k le_rfl) (norm_nonneg _)) 2
        _ = (g k) ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by ring
    nlinarith [sq_nonneg (⟪u₀, WithLp.toLp 2 (Φ₀ n ω)⟫ -
      ∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω)]
  calc
    ∫ ω, (arWeightedStateProj w θSeq Φ₀ ε n k ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (g k) ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 +
          2 * (∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω) ^ 2) ∂P := by
          refine integral_mono hint_proj
            ((hinit_int.const_mul (2 * (g k) ^ 2)).add (hsum_sq_int.const_mul 2)) fun ω ↦ ?_
          rw [hproj_eq]
          have hcs : ⟪u₀, WithLp.toLp 2 (Φ₀ n ω)⟫ ^ 2 ≤
              (g k) ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by
            calc ⟪u₀, WithLp.toLp 2 (Φ₀ n ω)⟫ ^ 2
                ≤ (‖u₀‖ * ‖WithLp.toLp 2 (Φ₀ n ω)‖) ^ 2 :=
                  sq_le_sq.mpr (by
                    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                    exact abs_real_inner_le_norm _ _)
              _ ≤ (g k * ‖WithLp.toLp 2 (Φ₀ n ω)‖) ^ 2 :=
                  pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right (hw_bound k le_rfl) (norm_nonneg _)) 2
              _ = (g k) ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by ring
          nlinarith [sq_nonneg (⟪u₀, WithLp.toLp 2 (Φ₀ n ω)⟫ -
            ∑ l ∈ Finset.range k, (u_l l).ofLp 0 * ε (l + 1) ω)]
    _ = 2 * (g k) ^ 2 * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P +
          2 * (σSq * ∑ l ∈ Finset.range k, ((u_l l).ofLp 0) ^ 2) := by
          rw [integral_add (hinit_int.const_mul _) (hsum_sq_int.const_mul _),
            integral_const_mul, integral_const_mul, hsum_sq_eq]
    _ ≤ 2 * (g k) ^ 2 * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P +
          2 * σSq * ∑ l ∈ Finset.range k, (g (k - 1 - l)) ^ 2 := by
          have hsum_u : ∑ l ∈ Finset.range k, ((u_l l).ofLp 0) ^ 2 ≤
              ∑ l ∈ Finset.range k, (g (k - 1 - l)) ^ 2 := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hle : |((u_l l).ofLp 0)| ≤ ‖u_l l‖ := by
              rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq (abs_nonneg _)]
              exact Real.sqrt_le_sqrt (by
                simpa [sq_abs] using Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
                  (Finset.mem_univ (0 : Fin p)))
            have hkl : k - 1 - l ≤ k := by omega
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (hg _)]
              exact hle.trans (hw_bound (k - 1 - l) hkl))
          nlinarith [hNoise.σSq_pos]

theorem measurable_arOlsEst {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {θSeq : ℕ → Fin p → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (n : ℕ) :
    Measurable (arOlsEst θSeq Φ₀ ε n) := by
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  have hstate : ∀ k, Measurable (fun ω ↦ varStateArray A Φ₀ ε n k ω) := fun k ↦
    ((hNoise.stronglyMeasurable_varStateArray A n k).mono ((arFiltration Φ₀ ε n).le k)).measurable
  have hS_meas : Measurable (fun ω ↦ varEmpCovPre A Φ₀ ε n ω) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [varEmpCovPre_def, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply i).comp (hstate k)).mul ((measurable_pi_apply j).comp (hstate k))
  have hc_meas : Measurable (fun ω ↦ arOlsCrossVec θSeq Φ₀ ε n ω) := by
    rw [measurable_pi_iff]; intro i
    simp only [arOlsCrossVec_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hobs : Measurable (fun ω ↦ arScalarObs θSeq Φ₀ ε n (k : ℤ) ω) := by
      have heq : (fun ω ↦ arScalarObs θSeq Φ₀ ε n (k : ℤ) ω) =
          fun ω ↦ varStateArray A Φ₀ ε n k ω 0 := by
        ext ω; rw [arScalarObs_natCast, arStateArray_def]
      rw [heq]
      exact (measurable_pi_apply 0).comp (hstate k)
    exact hobs.mul ((measurable_pi_apply i).comp (hstate (k - 1)))
  rw [measurable_pi_iff]; intro i
  simp only [arOlsEst_def, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hinv_ij : Measurable (fun ω ↦ (varEmpCovPre A Φ₀ ε n ω)⁻¹ i j) := by
    have heq : (fun ω ↦ (varEmpCovPre A Φ₀ ε n ω)⁻¹ i j) =
        fun ω ↦ ((varEmpCovPre A Φ₀ ε n ω).det)⁻¹ *
          (varEmpCovPre A Φ₀ ε n ω).adjugate i j := by
      ext ω
      simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [heq]
    have hdet_m : Measurable (fun ω ↦ (varEmpCovPre A Φ₀ ε n ω).det) :=
      (Continuous.matrix_det continuous_id).measurable.comp hS_meas
    have hadj_m : Measurable (fun ω ↦ (varEmpCovPre A Φ₀ ε n ω).adjugate i j) :=
      ((continuous_apply j).comp ((continuous_apply i).comp
        (Continuous.matrix_adjugate continuous_id))).measurable.comp hS_meas
    exact hdet_m.inv.mul hadj_m
  exact hinv_ij.mul ((measurable_pi_apply j).comp hc_meas)

end ProbabilityHelpers

/-! ### 2. Multivariate Cramér–Wold Martingale CLT (`\label{CvgMart}`, eq. `(3.23)`) -/

section MultivariateMartingaleCLT

/-- Standardized renormalized martingale vector
`M_n / √n = Re(V_n^{1/2} P_n⁻¹ (Z_n / √n) e_p)` (`\label{CvgMart}`, eq. `(3.23)`). -/
noncomputable def arRenormMartVec {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i : Fin p ↦
    (Real.sqrt (n : ℝ))⁻¹ *
      ((((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
        (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹).mulVec
        (((varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map Complex.ofReal).mulVec
          (Pi.single 0 1))) i).re

/-- Definitional expansion of `arRenormMartVec`. -/
theorem arRenormMartVec_def {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arRenormMartVec θSeq lam Φ₀ ε n ω =
      WithLp.toLp 2 fun i : Fin p ↦
        (Real.sqrt (n : ℝ))⁻¹ *
          ((((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
            (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹).mulVec
            (((varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map Complex.ofReal).mulVec
              (Pi.single 0 1))) i).re := by rfl

private lemma inner_arRenormMartVec_eq_arWeightedMartSum {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (u : EuclideanSpace ℝ (Fin p)) :
    ⟪arRenormMartVec θSeq lam Φ₀ ε n ω, u⟫ =
      arWeightedMartSum
        (fun m j ↦ ∑ i : Fin p, u.ofLp i *
          (((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq m)))).map Complex.ofReal *
            (arEigenMatrix (arEigenBranch θSeq lam m))⁻¹ : Matrix (Fin p) (Fin p) ℂ) i j).re)
        θSeq Φ₀ ε n ω := by
  let R : Matrix (Fin p) (Fin p) ℂ :=
    (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
      (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹
  let z : Fin p → ℝ :=
    (varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).mulVec (Pi.single 0 1)
  rw [arWeightedMartSum_eq_inv_sqrt_mul_dotProduct]
  rw [arRenormMartVec_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  have hsum_lhs :
      (∑ x : Fin p, u.ofLp x * ((Real.sqrt (n : ℝ))⁻¹ *
        ((R.mulVec
          (((varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map Complex.ofReal).mulVec
            (Pi.single 0 1))) x).re)) =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ x : Fin p, u.ofLp x *
        ((R.mulVec
          (((varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map Complex.ofReal).mulVec
            (Pi.single 0 1))) x).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum_lhs]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre_mul :
      ((R.mulVec
        (((varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map Complex.ofReal).mulVec
          (Pi.single 0 1))) i).re =
      ∑ j : Fin p, (R i j).re * z j := by
    have hz_c :
        (((varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map Complex.ofReal).mulVec
          (Pi.single 0 1)) =
        fun j : Fin p ↦ (z j : ℂ) := by
      ext j
      simp only [z, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hz_c]
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [R]; ring

theorem measurable_arRenormMartVec {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {lam : Fin p → ℂ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (n : ℕ) :
    Measurable (arRenormMartVec θSeq lam Φ₀ ε n) := by
  have heq : arRenormMartVec θSeq lam Φ₀ ε n =
      (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) ∘
        fun ω i ↦ ⟪arRenormMartVec θSeq lam Φ₀ ε n ω,
          WithLp.toLp 2 (Pi.single i (1 : ℝ))⟫ := by
    ext ω i
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  let wi : ℕ → Fin p → ℝ := fun m j ↦ ∑ k : Fin p, ((Pi.single i (1 : ℝ) : Fin p → ℝ) k) *
    (((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq m)))).map Complex.ofReal *
      (arEigenMatrix (arEigenBranch θSeq lam m))⁻¹ : Matrix (Fin p) (Fin p) ℂ) k j).re
  have hinner_eq :
      (fun ω ↦ ⟪arRenormMartVec θSeq lam Φ₀ ε n ω, WithLp.toLp 2 (Pi.single i (1 : ℝ))⟫) =
      arWeightedMartSum wi θSeq Φ₀ ε n := by
    ext ω
    simpa [wi] using inner_arRenormMartVec_eq_arWeightedMartSum θSeq lam Φ₀ ε n ω
      (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  rw [hinner_eq]
  have heq_sum :
      arWeightedMartSum wi θSeq Φ₀ ε n =
      fun ω ↦ ∑ j ∈ Finset.range n, arWeightedMartDiff wi θSeq Φ₀ ε n j ω := by
    ext ω; exact arWeightedMartSum_def wi θSeq Φ₀ ε n ω
  rw [heq_sum]
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hsm := (isMartingaleDiffArray_iff.mp
    (isMartingaleDiffArray_arWeightedMartDiff hNoise wi θSeq) n j (Finset.mem_range.mp hj)).1
  exact (hsm.mono ((arFiltration Φ₀ ε n).le (j + 1))).measurable

theorem posDef_smul_arPrecisionReal {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam)
    (him : ∀ j : Fin p, (lam j).im = 0) (hσ : 0 < σSq) :
    (σSq • arPrecisionReal lam σSq).PosDef := by
  have hH := posDef_arPrecisionReal hH1 hH21 him hσ
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun {x} hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    congr 1
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH.isHermitian.eq
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hσ (hH.dotProduct_mulVec_pos hx)

theorem real_transform_of_im_eq_zero {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (him : ∀ j : Fin p, (lam j).im = 0) :
    ∃ n₀ ≥ 1, ∀ n > n₀,
      let R := (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
        (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹
      (∀ i j : Fin p, (R i j).im = 0) ∧
      R = (R.map Complex.re).map Complex.ofReal := by
  obtain ⟨n₀, hn₀, hreal⟩ := exists_real_diag_arCompanion_of_im_eq_zero hH1 him
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  obtain ⟨him_n, hinj_r, hne_r, _, _⟩ := hreal n hn
  let μR : Fin p → ℝ := fun j ↦ (arEigenBranch θSeq lam n j).re
  have hμ_coe : arEigenBranch θSeq lam n = fun j ↦ (μR j : ℂ) := by
    ext j; apply Complex.ext <;> simp [μR, him_n j]
  have hP_coe :
      arEigenMatrix (arEigenBranch θSeq lam n) = (arEigenMatrix μR).map Complex.ofReal := by
    ext i j; simp [arEigenMatrix_apply, hμ_coe]
  have hPinv_coe :
      (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ = ((arEigenMatrix μR)⁻¹).map Complex.ofReal := by
    have hdet_r : IsUnit (arEigenMatrix μR).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arEigenMatrix hinj_r hne_r)
    refine Matrix.inv_eq_left_inv ?_
    rw [hP_coe]
    have hmul := Matrix.nonsing_inv_mul (arEigenMatrix μR) hdet_r
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hmul i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] at hij ⊢
    split_ifs at hij ⊢ <;> simpa using hij
  let Rreal : Matrix (Fin p) (Fin p) ℝ :=
    arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n))) * (arEigenMatrix μR)⁻¹
  have hR_coe :
      (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
        (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ =
      Rreal.map Complex.ofReal := by
    rw [hPinv_coe]
    ext i j
    simp [Rreal, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine ⟨fun i j ↦ by rw [hR_coe, Matrix.map_apply, Complex.ofReal_im], ?_⟩
  rw [hR_coe]
  ext i j
  simp

/-- **Multivariate Cramér–Wold martingale CLT** (`\label{CvgMart}`, eq. `(3.23)`): under `(H₁)`,
`(H₂₁)`, `(H₃)`, `IsNearlyUnstableNoise`, and purely real limit eigenvalues of `A`,
`M_n / √n = V_n^{1/2} P_n⁻¹ (Z_n / √n) e_p` converges in distribution to `𝒩_p(0, σ² H)`. -/
theorem tendstoInDistribution_arRenormMartVec_realSpectrum {p : ℕ} [NeZero p] {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (him : ∀ j : Fin p, (lam j).im = 0)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 (σSq • arPrecisionReal lam σSq)) P') :
    TendstoInDistribution (arRenormMartVec θSeq lam Φ₀ ε) atTop Z (fun _ ↦ P) P' := by
  have hS_pos := posDef_smul_arPrecisionReal hH1 hH21 him hNoise.σSq_pos
  rw [ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff hS_pos.posSemidef
    (fun n ↦ (measurable_arRenormMartVec hNoise n).aemeasurable) hZ]
  intro u
  let w : ℕ → Fin p → ℝ := fun m j ↦ ∑ i : Fin p, u.ofLp i *
    (((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq m)))).map Complex.ofReal *
      (arEigenMatrix (arEigenBranch θSeq lam m))⁻¹ : Matrix (Fin p) (Fin p) ℂ) i j).re
  let τSq : ℝ := u.ofLp ⬝ᵥ (arPrecisionReal lam σSq).mulVec u.ofLp
  have hτ_nonneg : 0 ≤ τSq :=
    (posDef_arPrecisionReal hH1 hH21 him hNoise.σSq_pos).posSemidef.dotProduct_mulVec_nonneg u.ofLp
  obtain ⟨n₀, hn₀, hR_real⟩ := real_transform_of_im_eq_zero hH1 him
  have hHoriz : ∀ {m : ℕ → ℕ} {r : ℝ}, 0 < r →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 r) →
      ∀ {δ : ℝ}, 0 < δ →
        Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
          |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n),
            (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) - r * τSq|})
          atTop (𝓝 0) := by
    intro m r hr hm δ hδ
    let quadForm : Matrix (Fin p) (Fin p) ℝ → ℝ := fun M ↦ u.ofLp ⬝ᵥ M.mulVec u.ofLp
    have hcont_quad : Continuous quadForm := by
      dsimp only [quadForm, dotProduct, Matrix.mulVec]
      fun_prop
    have hgram_lim : ∀ {ε' : ℝ}, 0 < ε' →
        Tendsto (fun n ↦ P.real {ω | ε' ≤
          dist (arRenormGramReal θSeq lam Φ₀ ε n (m n) ω) (arPrecisionReal lam σSq)})
          atTop (𝓝 0) := by
      intro ε' hε'
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_)
        (tendsto_measureReal_arRenormGramComplex_horizon hH1 hH21 hH3 hNoise hr hm hε')
      simp only [Set.mem_ofPred_eq, dist_eq_norm] at hω ⊢
      have hreal_eq : arPrecisionReal lam σSq = (arPrecisionComplex lam σSq).map Complex.re := by
        ext i j; simp [arPrecisionReal_def, arPrecisionComplex_def, arPrecisionStdReal_def]
      have hle :
          ‖arRenormGramReal θSeq lam Φ₀ ε n (m n) ω - arPrecisionReal lam σSq‖ ≤
            ‖arRenormGramComplex θSeq lam Φ₀ ε n (m n) ω - arPrecisionComplex lam σSq‖ := by
        rw [arRenormGramReal_def, hreal_eq, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
        simp only [Matrix.sub_apply, Matrix.map_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        have hre := Complex.abs_re_le_norm
          (arRenormGramComplex θSeq lam Φ₀ ε n (m n) ω i j - arPrecisionComplex lam σSq i j)
        exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; simpa [Complex.sub_re] using hre)
      exact hω.trans hle
    have hm_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := by
      filter_upwards [eventually_ge_atTop 1,
        hm.eventually (lt_mem_nhds (half_lt_self hr) : ∀ᶠ x : ℝ in 𝓝 r, r / 2 < x)] with
        n hn hmn
      have hpos_r : 0 < (m n : ℝ) / (n : ℝ) := (half_pos hr).trans hmn
      have hm_pos : 0 < (m n : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hpos_r
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
    have hev_id : ∀ᶠ n : ℕ in atTop,
        P.real {ω | δ ≤
          |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
            (arWeightedStateProj w θSeq Φ₀ ε n k ω) ^ 2) - r * τSq|} =
        P.real {ω | δ ≤
          |((m n : ℝ) / (n : ℝ)) * quadForm (arRenormGramReal θSeq lam Φ₀ ε n (m n) ω) -
            r * quadForm (arPrecisionReal lam σSq)|} := by
      filter_upwards [eventually_gt_atTop n₀, hm_ge] with n hn hm1
      obtain ⟨_, hR_eq⟩ := hR_real n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hn₀.trans hn.le)
      have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
      let R : Matrix (Fin p) (Fin p) ℂ :=
        (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
          (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹
      let Rre : Matrix (Fin p) (Fin p) ℝ := R.map Complex.re
      have hw_eq : w n = Rreᵀ.mulVec u.ofLp := by
        ext b
        simp [w, Rre, R, Matrix.mulVec, dotProduct, mul_comm]
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq]
      let S : Matrix (Fin p) (Fin p) ℝ :=
        (m n : ℝ)⁻¹ • varEmpCovHorizon (fun l ↦ arCompanion (θSeq l)) Φ₀ ε n (m n) ω
      have hgram_eq : arRenormGramReal θSeq lam Φ₀ ε n (m n) ω = Rre * S * Rreᵀ := by
        rw [arRenormGramReal_def, arRenormGramComplex_def]
        have hR_coe : R = Rre.map Complex.ofReal := hR_eq
        have hprod : R * S.map Complex.ofReal * Rᵀ = (Rre * S * Rreᵀ).map Complex.ofReal := by
          rw [hR_coe]
          ext i j
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
            Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        rw [hprod]
        ext i j
        simp
      have hquad_eq :
          quadForm (arRenormGramReal θSeq lam Φ₀ ε n (m n) ω) =
            (m n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
              (arWeightedStateProj w θSeq Φ₀ ε n k ω) ^ 2 := by
        dsimp only [quadForm]
        rw [hgram_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hw_eq]
        dsimp only [S]
        rw [varEmpCovHorizon_def]
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, arWeightedStateProj_def, sq]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hquad_eq]
      dsimp only [quadForm, τSq]
      field_simp [hn_pos.ne', hm_pos.ne']
    exact (tendsto_measureReal_const_mul_continuous_sub_ge hm hgram_lim hcont_quad hδ).congr'
      (hev_id.mono fun _ h ↦ h.symm)
  let v_raw : ℝ≥0 := ⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ_nonneg⟩
  have : IsProbabilityMeasure (gaussianReal 0 v_raw) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v_raw
  have hclt := tendstoInDistribution_arWeightedMartSum hNoise hτ_nonneg hHoriz
    (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 v_raw)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hcongr_x :
      (fun n ω ↦ ⟪arRenormMartVec θSeq lam Φ₀ ε n ω, u⟫) =
        arWeightedMartSum w θSeq Φ₀ ε := by
    ext n ω
    exact inner_arRenormMartVec_eq_arWeightedMartSum θSeq lam Φ₀ ε n ω u
  have hcongr_v :
      v_raw =
        ⟨u.ofLp ⬝ᵥ (σSq • arPrecisionReal lam σSq).mulVec u.ofLp,
          hS_pos.posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩ := by
    apply NNReal.coe_injective
    dsimp only [v_raw, τSq]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  convert hclt using 2
  · exact inner_zero_left u
  · exact hcongr_v.symm

end MultivariateMartingaleCLT

end Papers.arxiv_2211_03385

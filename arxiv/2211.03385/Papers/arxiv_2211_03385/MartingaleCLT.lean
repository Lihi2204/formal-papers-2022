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

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2211_03385.Consistency

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Martingale Difference Array CLT and Cramér–Wold Convergence for Nearly Unstable AR(p)

This module develops the martingale central limit machinery of Section 3.4 of Marie Badreau and
Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly unstable processes*
(`arXiv:2211.03385v2`):

1. **Row-wise predictable linear martingale difference arrays** (`\label{Mart}`, eq. `(3.18)`):
   for any deterministic sequence of weight vectors `w : ℕ → Fin p → ℝ`, the scalar array
   `m_{n, j}^{(w)} = (√n)⁻¹ ⟨w_n, Φ_{n, j}⟩ ε_{j+1}` is adapted and square-integrable with
   zero conditional expectation given `ℱ_{n, j} = σ(Φ_{n, 0}, ε_1, …, ε_j)`.
2. **Predictable quadratic variation and conditional Lindeberg verification** (`\label{CvgCroch}`,
   `\label{Lindeberg}`, `\label{CvgSupXi}`, `\label{CvgMartCompl}`): whenever the weighted
   empirical Gram form `n⁻¹ ∑_{j < m_n} ⟨w_n, Φ_{n, j}⟩²` converges in probability to `r * τ²`
   along every proportional horizon `m_n / n → r > 0`, the maximal single-step normalized energy
   `max_{j < n} n⁻¹ ⟨w_n, Φ_{n, j}⟩²` vanishes in probability and the conditional Lindeberg
   condition holds, yielding `∑_{j < n} m_{n, j}^{(w)} → 𝒩(0, σ² τ²)` in distribution.
3. **Multivariate Cramér–Wold CLT for the renormalized martingale vector** (`\label{CvgMart}`,
   eq. `(3.23)`): under real limit eigenvalues, `M_n / √n = V_n^{1/2} P_n⁻¹ (Z_n / √n) e_p`
   converges in distribution to `𝒩_p(0, σ² H)`.

## Main declarations

* `arWeightedStateProj`, `arWeightedMartDiff`, `arWeightedMartSum`: row-wise weighted state
  projections and martingale difference array (`\label{Mart}`).
* `isMartingaleDiffArray_arWeightedMartDiff`, `condExp_sq_arWeightedMartDiff_ae_eq`: martingale
  difference property and predictable quadratic variation (`\label{CvgCroch}`).
* `tendsto_measureReal_max_weightedStateProj_sq_zero`, `isCondLindebergArray_arWeightedMartDiff`:
  maximal normalized energy negligibility (`\label{CvgSupXi}`) and conditional Lindeberg
  condition (`\label{Lindeberg}`).
* `tendstoInDistribution_arWeightedMartSum`: univariate martingale array CLT for weighted sums
  (`\label{CvgMartCompl}`).
* `arRenormMartVec`, `tendstoInDistribution_arRenormMartVec_realSpectrum`: multivariate
  Cramér–Wold CLT `M_n / √n → 𝒩_p(0, σ² H)` under real limit spectrum (`\label{CvgMart}`).

## Source correspondence

* Section 3.4 (`\label{Mart}`, `\label{CvgCroch}`, `\label{Lindeberg}`, `\label{CvgSupXi}`,
  `\label{CvgMart}`, `\label{CvgMartCompl}`): all definitions and theorems in this module.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

/-! ### 1. Weighted Predictable Projections and Martingale Difference Array (`\label{Mart}`) -/

section WeightedMartingaleArray

/-- Predictable linear state projection `⟨w_n, Φ_{n, k}(ω)⟩` (`\label{Mart}`, eq. `(3.18)`). -/
def arWeightedStateProj {p : ℕ} [NeZero p] {Ω : Type*} (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n k : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin p, w n i * varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω i

/-- Definitional expansion of `arWeightedStateProj`. -/
theorem arWeightedStateProj_def {p : ℕ} [NeZero p] {Ω : Type*} (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n k : ℕ) (ω : Ω) :
    arWeightedStateProj w θSeq Φ₀ ε n k ω =
      ∑ i : Fin p, w n i * varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω i := by rfl

/-- Standardized scalar martingale difference `m_{n, j}^{(w)} = (√n)⁻¹ ⟨w_n, Φ_{n, j}⟩ ε_{j+1}`
(`\label{Mart}`, eq. `(3.18)`). -/
noncomputable def arWeightedMartDiff {p : ℕ} [NeZero p] {Ω : Type*} (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n j : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω * ε (j + 1) ω)

/-- Standardized row sum `∑_{j < n} m_{n, j}^{(w)}` (`\label{Mart}`). -/
noncomputable def arWeightedMartSum {p : ℕ} [NeZero p] {Ω : Type*} (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, arWeightedMartDiff w θSeq Φ₀ ε n j ω

/-- Definitional expansion of `arWeightedMartSum`. -/
theorem arWeightedMartSum_def {p : ℕ} [NeZero p] {Ω : Type*} (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    arWeightedMartSum w θSeq Φ₀ ε n ω =
      ∑ j ∈ Finset.range n, arWeightedMartDiff w θSeq Φ₀ ε n j ω := by rfl

theorem arWeightedMartSum_eq_inv_sqrt_mul_dotProduct {p : ℕ} [NeZero p] {Ω : Type*}
    (w : ℕ → Fin p → ℝ) (θSeq : ℕ → Fin p → ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ)
    (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arWeightedMartSum w θSeq Φ₀ ε n ω =
      (Real.sqrt (n : ℝ))⁻¹ *
        (w n ⬝ᵥ (varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).mulVec (Pi.single 0 1)) := by
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  rw [arWeightedMartSum, varMartTerm_eq_sum_range]
  simp only [arWeightedMartDiff, arWeightedStateProj, ← Finset.mul_sum, dotProduct,
    Matrix.mulVec, Matrix.sum_apply, Matrix.vecMulVec_apply, arNoiseVec_apply, Pi.single_apply]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum (a := w n i)
    (f := fun j ↦ ∑ x : Fin p,
      (varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n j ω i *
        if x = 0 then ε (j + 1) ω else 0) * if x = 0 then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heps : (∑ k : Fin p, varStateArray A Φ₀ ε n j ω i *
      (if k = 0 then ε (j + 1) ω else 0) * if k = 0 then (1 : ℝ) else 0) =
      varStateArray A Φ₀ ε n j ω i * ε (j + 1) ω := by
    rw [Finset.sum_eq_single (0 : Fin p)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  rw [heps]
  ring

theorem stronglyMeasurable_arWeightedStateProj {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (n k : ℕ) :
    StronglyMeasurable[arFiltration Φ₀ ε n k] (arWeightedStateProj w θSeq Φ₀ ε n k) := by
  have heq : arWeightedStateProj w θSeq Φ₀ ε n k =
      ∑ i : Fin p, fun ω ↦ w n i * varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω i := by
    ext ω; simp [arWeightedStateProj]
  rw [heq]
  refine Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin p)) fun i _ ↦ ?_
  refine StronglyMeasurable.const_mul ?_ (w n i)
  exact (continuous_apply i).comp_stronglyMeasurable
    (hNoise.stronglyMeasurable_varStateArray (fun m ↦ arCompanion (θSeq m)) n k)

theorem memLp_two_arWeightedStateProj {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (n k : ℕ) :
    MemLp (arWeightedStateProj w θSeq Φ₀ ε n k) 2 P := by
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  have heq : arWeightedStateProj w θSeq Φ₀ ε n k =
      ∑ i : Fin p, fun ω ↦ w n i * varStateArray A Φ₀ ε n k ω i := by
    ext ω; simp [arWeightedStateProj, A]
  rw [heq]
  refine memLp_finsetSum' (Finset.univ : Finset (Fin p)) fun i _ ↦ ?_
  have hinit_coord (l : Fin p) : MemLp (fun ω ↦ Φ₀ n ω l) 2 P := by
    have hmeas_l : Measurable (fun ω ↦ Φ₀ n ω l) :=
      (measurable_pi_apply l).comp (hNoise.measurable_init n)
    refine (memLp_two_iff_integrable_sq hmeas_l.aestronglyMeasurable).mpr ?_
    have hdom_init : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2) P := by
      simpa using (hNoise.memLp_init n).integrable_norm_rpow (by norm_num) (by simp)
    refine Integrable.mono' hdom_init
      (hmeas_l.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_eq_of_L2,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simpa using Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
  have hcoord : MemLp (fun ω ↦ varStateArray A Φ₀ ε n k ω i) 2 P := by
    have hdecomp : (fun ω ↦ varStateArray A Φ₀ ε n k ω i) =
        (∑ l : Fin p, fun ω ↦ (A n ^ k) i l * Φ₀ n ω l) +
          ∑ j ∈ Finset.range k, fun ω ↦ (A n ^ j) i 0 * ε (k - j) ω := by
      ext ω
      simp [varStateArray_eq_pow_add_sum, Matrix.mulVec, dotProduct, arNoiseVec_apply]
    rw [hdecomp]
    refine (memLp_finsetSum' (Finset.univ : Finset (Fin p)) fun l _ ↦
      (hinit_coord l).const_smul ((A n ^ k) i l)).add
      (memLp_finsetSum' (Finset.range k) fun j hj ↦ ?_)
    have hpos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
    have hmem_eps : MemLp (ε (k - j)) 2 P := by
      simpa only [Nat.sub_add_cancel hpos] using hNoise.memLp_noise_succ (k - j - 1)
    exact hmem_eps.const_smul ((A n ^ j) i 0)
  exact hcoord.const_smul (w n i)

theorem memLp_two_arWeightedMartDiff {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (n j : ℕ) :
    MemLp (arWeightedMartDiff w θSeq Φ₀ ε n j) 2 P := by
  have hsm_proj : StronglyMeasurable[arFiltration Φ₀ ε n j]
      (arWeightedStateProj w θSeq Φ₀ ε n j) :=
    stronglyMeasurable_arWeightedStateProj hNoise w θSeq n j
  have hmem_proj : MemLp (arWeightedStateProj w θSeq Φ₀ ε n j) 2 P :=
    memLp_two_arWeightedStateProj hNoise w θSeq n j
  have hmeas_ar : arFiltration Φ₀ ε n j =
      MeasurableSpace.comap
        (fun ω ↦ (Φ₀ n ω, fun l : Fin j ↦ ε (l.val + 1) ω)) inferInstance :=
    arFiltration_apply_of_measurable (hNoise.measurable_init n) fun l _ ↦ hNoise.measurable_noise l
  have hind_sq : IndepFun (fun ω ↦ (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2)
      (fun ω ↦ (ε (j + 1) ω) ^ 2) P := by
    have hm1 : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Φ₀ n ω, fun l : Fin j ↦ ε (l.val + 1) ω)) inferInstance]
        (fun ω ↦ (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) := by
      rw [← hmeas_ar]; exact (hsm_proj.measurable.pow_const 2)
    have hm2 : MeasurableSpace.comap (fun ω ↦ (ε (j + 1) ω) ^ 2) Real.measurableSpace ≤
        MeasurableSpace.comap (ε (j + 1)) Real.measurableSpace := by
      rw [show (fun ω ↦ (ε (j + 1) ω) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ ε (j + 1) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.pow_const 2).comap_le
    exact indep_of_indep_of_le (hNoise.indepFun_init_prefix_noise_succ n j) hm1.comap_le hm2
  have hprod_mem : MemLp (fun ω ↦ arWeightedStateProj w θSeq Φ₀ ε n j ω * ε (j + 1) ω) 2 P := by
    refine (memLp_two_iff_integrable_sq
      ((hsm_proj.mono ((arFiltration Φ₀ ε n).le j)).measurable.mul
        (hNoise.measurable_noise j)).aestronglyMeasurable).mpr ?_
    have hsq_eq : (fun x ↦ (arWeightedStateProj w θSeq Φ₀ ε n j * ε (j + 1)) x ^ 2) =
        fun ω ↦ (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2 * (ε (j + 1) ω) ^ 2 := by
      ext ω; simp only [Pi.mul_apply]; ring
    rw [hsq_eq]
    exact ProbabilityTheory.IndepFun.integrable_mul hind_sq
      hmem_proj.integrable_sq (hNoise.integrable_sq_noise_succ j)
  exact hprod_mem.const_smul (Real.sqrt (n : ℝ))⁻¹

theorem isMartingaleDiffArray_arWeightedMartDiff {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) :
    IsMartingaleDiffArray (arWeightedMartDiff w θSeq Φ₀ ε)
      (arFiltration Φ₀ ε) id (fun _ ↦ P) := by
  refine isMartingaleDiffArray_iff.mpr fun n j _ ↦ ?_
  have hsm_proj : StronglyMeasurable[arFiltration Φ₀ ε n j]
      (arWeightedStateProj w θSeq Φ₀ ε n j) :=
    stronglyMeasurable_arWeightedStateProj hNoise w θSeq n j
  have hsm_eps : StronglyMeasurable[arFiltration Φ₀ ε n (j + 1)] (ε (j + 1)) := by
    rw [arFiltration_apply_of_measurable (hNoise.measurable_init n)
      fun l _ ↦ hNoise.measurable_noise l]
    have hmeas_eps : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Φ₀ n ω, fun l : Fin (j + 1) ↦ ε (l.val + 1) ω)) inferInstance]
        (ε (j + 1)) :=
      (measurable_pi_apply (Fin.last j)).comp
        (measurable_snd.comp
          (comap_measurable (fun ω ↦ (Φ₀ n ω, fun l : Fin (j + 1) ↦ ε (l.val + 1) ω))))
    exact hmeas_eps.stronglyMeasurable
  have hmem := memLp_two_arWeightedMartDiff hNoise w θSeq n j
  refine ⟨?_, hmem, hmem.integrable one_le_two, ?_⟩
  · exact ((hsm_proj.mono ((arFiltration Φ₀ ε n).mono (Nat.le_succ j))).mul hsm_eps).const_mul _
  · have hleft : StronglyMeasurable[arFiltration Φ₀ ε n j]
        (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * arWeightedStateProj w θSeq Φ₀ ε n j ω) :=
      hsm_proj.const_mul _
    have heq : ((fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * arWeightedStateProj w θSeq Φ₀ ε n j ω) *
        ε (j + 1)) = arWeightedMartDiff w θSeq Φ₀ ε n j := by
      ext ω; simp [arWeightedMartDiff, mul_assoc]
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hleft
      (by rw [heq]; exact hmem.integrable one_le_two)
      (hNoise.integrable_noise_succ j)
    rw [← heq]
    filter_upwards [hpull, hNoise.condExp_noise_arFiltration_ae_eq n j] with ω hp hc
    simp only [Pi.mul_apply, Pi.zero_apply] at hp hc ⊢
    rw [hp, hc, mul_zero]

theorem condExp_sq_arWeightedMartDiff_ae_eq {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (w : ℕ → Fin p → ℝ)
    (θSeq : ℕ → Fin p → ℝ) (n j : ℕ) :
    P[fun ω' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 | arFiltration Φ₀ ε n j] =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ * (σSq * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) := by
  have hmem := memLp_two_arWeightedMartDiff hNoise w θSeq n j
  have hsm_proj := stronglyMeasurable_arWeightedStateProj hNoise w θSeq n j
  have hleft : StronglyMeasurable[arFiltration Φ₀ ε n j]
      (fun ω ↦ (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) :=
    (hsm_proj.pow 2).const_mul _
  have hsq_eq : (fun ω' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2) =
      (fun ω' ↦ (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) *
        (fun ω' ↦ (ε (j + 1) ω') ^ 2) := by
    ext ω'
    simp only [arWeightedMartDiff, Pi.mul_apply, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [hsq_eq]
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hleft
    (by rw [← hsq_eq]; exact hmem.integrable_sq) (hNoise.integrable_sq_noise_succ j)
  filter_upwards [hpull, hNoise.condExp_sq_noise_arFiltration_ae_eq n j] with ω hp hc
  simp only [Pi.mul_apply] at hp hc ⊢
  rw [hp, hc]
  ring

end WeightedMartingaleArray

/-! ### 2. Grid Monotonicity, Conditional Lindeberg, and Univariate CLT (`\label{Lindeberg}`) -/

section WeightedArrayCLT

/-- **Negligibility of the maximum single-step normalized energy** (`\label{CvgSupXi}`): if the
normalized partial energy sums `(n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n), (arWeightedStateProj ... j)²`
converge in `P.real`-probability to `r * τSq` along every proportional horizon `m n / n → r > 0`,
then for every `η > 0`, the probability that any step `j < n` exceeds `η * n` tends to `0`. -/
theorem tendsto_measureReal_exists_weightedStateProj_sq_ge {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Fin p → ℝ} {θSeq : ℕ → Fin p → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {τSq : ℝ}
    (hHoriz : ∀ {m : ℕ → ℕ} {r : ℝ}, 0 < r →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 r) →
      ∀ {δ : ℝ}, 0 < δ →
        Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
          |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n),
            (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) - r * τSq|})
          atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ j ∈ Finset.range n,
      η ≤ (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2})
      atTop (𝓝 0) := by
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 * τSq / η)
  let K' : ℕ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)
  have hK'_real : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr hK'_pos
  have hgrid_step : τSq / (K' : ℝ) < η / 2 := by
    have hK_lt : 2 * τSq / η < (K' : ℝ) := hK_gt.trans_le (Nat.cast_le.mpr (le_max_left K 1))
    have h2τ : 2 * τSq < (K' : ℝ) * η := (div_lt_iff₀ hη).mp hK_lt
    rw [div_lt_iff₀ hK'_real]
    linarith
  let U : ℕ → ℕ → Ω → ℝ := fun n m ω ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2
  let mLo : ℕ → ℕ → ℕ := fun s n ↦ (s * n) / K'
  let mHi : ℕ → ℕ → ℕ := fun s n ↦ ((s + 1) * n) / K' + 1
  have hmLo_lim : ∀ s : ℕ, Tendsto (fun n : ℕ ↦ (mLo s n : ℝ) / (n : ℝ))
      atTop (𝓝 ((s : ℝ) / (K' : ℝ))) := fun s ↦ by
    rw [Metric.tendsto_nhds]; intro ε' hε'
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε')
    refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))
    have h1 : (mLo s n : ℝ) * (K' : ℝ) ≤ (s : ℝ) * (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (s * n) K'
    have h2 : (s : ℝ) * (n : ℝ) < ((mLo s n : ℝ) + 1) * (K' : ℝ) := by
      have hlt := Nat.lt_mul_div_succ (s * n) hK'_pos
      have hlt' : (s : ℝ) * (n : ℝ) < (K' : ℝ) * ((mLo s n : ℝ) + 1) := by exact_mod_cast hlt
      linarith
    rw [Real.dist_eq, abs_lt]
    have hupper : (mLo s n : ℝ) / (n : ℝ) - (s : ℝ) / (K' : ℝ) < ε' := by
      have : (mLo s n : ℝ) / (n : ℝ) ≤ (s : ℝ) / (K' : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hK'_real]; exact h1
      linarith
    have hlower : -ε' < (mLo s n : ℝ) / (n : ℝ) - (s : ℝ) / (K' : ℝ) := by
      have hinv_lt : 1 / (n : ℝ) < ε' := by
        rw [div_lt_iff₀ hn_pos]
        have hN_lt : 1 / ε' < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
        have h1' : 1 < (n : ℝ) * ε' := (div_lt_iff₀ hε').mp hN_lt
        linarith
      have hsub : (s : ℝ) / (K' : ℝ) - (mLo s n : ℝ) / (n : ℝ) < 1 / (n : ℝ) := by
        rw [div_sub_div _ _ hK'_real.ne' hn_pos.ne',
          div_lt_div_iff₀ (mul_pos hK'_real hn_pos) hn_pos]
        nlinarith
      linarith
    exact ⟨hlower, hupper⟩
  have hmHi_lim : ∀ s : ℕ, Tendsto (fun n : ℕ ↦ (mHi s n : ℝ) / (n : ℝ))
      atTop (𝓝 (((s + 1 : ℕ) : ℝ) / (K' : ℝ))) := fun s ↦ by
    have heq : (fun n : ℕ ↦ (mHi s n : ℝ) / (n : ℝ)) =
        fun n : ℕ ↦ (mLo (s + 1) n : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
      ext n; simp [mHi, mLo, add_div]
    rw [heq]
    simpa only [add_zero] using (hmLo_lim (s + 1)).add tendsto_one_div_atTop_nhds_zero_nat
  have hU_lo : ∀ s : ℕ, ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ |U n (mLo s n) ω - ((s : ℝ) / (K' : ℝ)) * τSq|})
        atTop (𝓝 0) := by
    intro s δ hδ
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [U, mLo, zero_mul, Nat.zero_div, Finset.range_zero, Finset.sum_empty, mul_zero,
        Nat.cast_zero, zero_div, sub_self, abs_zero]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ by
        have hempty : {ω : Ω | δ ≤ (0 : ℝ)} = ∅ := by ext; simp [not_le_of_gt hδ]
        simp [hempty])
    · exact hHoriz (div_pos (Nat.cast_pos.mpr hs) hK'_real) (hmLo_lim s) hδ
  have hU_hi : ∀ s : ℕ, ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun n : ℕ ↦
        P.real {ω | δ ≤ |U n (mHi s n) ω - (((s + 1 : ℕ) : ℝ) / (K' : ℝ)) * τSq|})
        atTop (𝓝 0) := fun s {δ} hδ ↦
    hHoriz (div_pos (Nat.cast_pos.mpr (Nat.succ_pos s)) hK'_real) (hmHi_lim s) hδ
  have hdiff_lim : ∀ s : ℕ,
      Tendsto (fun n : ℕ ↦
        P.real {ω | η / 2 ≤ |(U n (mHi s n) ω - U n (mLo s n) ω) - τSq / (K' : ℝ)|})
        atTop (𝓝 0) := by
    intro s
    have hδ4 : 0 < η / 4 := by linarith
    have hsum := (hU_hi s hδ4).add (hU_lo s hδ4)
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
    let S₁ : Set Ω := {ω | η / 4 ≤ |U n (mHi s n) ω - (((s + 1 : ℕ) : ℝ) / (K' : ℝ)) * τSq|}
    let S₂ : Set Ω := {ω | η / 4 ≤ |U n (mLo s n) ω - ((s : ℝ) / (K' : ℝ)) * τSq|}
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : |U n (mHi s n) ω - (((s + 1 : ℕ) : ℝ) / (K' : ℝ)) * τSq| < η / 4 :=
      lt_of_not_ge hnot.1
    have h2 : |U n (mLo s n) ω - ((s : ℝ) / (K' : ℝ)) * τSq| < η / 4 :=
      lt_of_not_ge hnot.2
    have hstep_eq : (((s + 1 : ℕ) : ℝ) / (K' : ℝ)) * τSq - ((s : ℝ) / (K' : ℝ)) * τSq =
        τSq / (K' : ℝ) := by
      push_cast; ring
    have htri : |(U n (mHi s n) ω - U n (mLo s n) ω) - τSq / (K' : ℝ)| ≤
        |U n (mHi s n) ω - (((s + 1 : ℕ) : ℝ) / (K' : ℝ)) * τSq| +
          |U n (mLo s n) ω - ((s : ℝ) / (K' : ℝ)) * τSq| := by
      rw [← hstep_eq, show (U n (mHi s n) ω - U n (mLo s n) ω) -
          ((((s + 1 : ℕ) : ℝ) / (K' : ℝ)) * τSq - ((s : ℝ) / (K' : ℝ)) * τSq) =
        (U n (mHi s n) ω - (((s + 1 : ℕ) : ℝ) / (K' : ℝ)) * τSq) -
          (U n (mLo s n) ω - ((s : ℝ) / (K' : ℝ)) * τSq) by ring]
      exact abs_sub _ _
    exact not_le_of_gt (by linarith :
      |(U n (mHi s n) ω - U n (mLo s n) ω) - τSq / (K' : ℝ)| < η / 2) hω
  have hfin_sum :
      Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range K',
        P.real {ω | η / 2 ≤ |(U n (mHi s n) ω - U n (mLo s n) ω) - τSq / (K' : ℝ)|})
        atTop (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.range K') fun s _ ↦ hdiff_lim s
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hfin_sum
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsub : {ω : Ω | ∃ j ∈ Finset.range n,
      η ≤ (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2} ⊆
      ⋃ s ∈ Finset.range K',
        {ω : Ω | η / 2 ≤ |(U n (mHi s n) ω - U n (mLo s n) ω) - τSq / (K' : ℝ)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.mem_range, Set.mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨j, hj_lt, hj_ge⟩ := hω
    let s : ℕ := (j * K') / n
    have hs_lt : s < K' := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hj_lt)).mpr
      ((Nat.mul_lt_mul_of_pos_right hj_lt hK'_pos).trans_eq (Nat.mul_comm n K'))
    have hmLo_le : mLo s n ≤ j := by
      have h1 : s * n ≤ j * K' := Nat.div_mul_le_self (j * K') n
      have h2 : (s * n) / K' ≤ (j * K') / K' := Nat.div_le_div_right h1
      rwa [Nat.mul_div_cancel j hK'_pos] at h2
    have hj_lt_mHi : j < mHi s n := by
      have h1 : j * K' < (s + 1) * n :=
        (Nat.lt_mul_div_succ (j * K') (Nat.zero_lt_of_lt hj_lt)).trans_eq
          (Nat.mul_comm n (s + 1))
      have h2 : j ≤ ((s + 1) * n) / K' := (Nat.le_div_iff_mul_le hK'_pos).mpr h1.le
      exact Nat.lt_succ_of_le h2
    have hU_le : (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2 ≤
        U n (mHi s n) ω - U n (mLo s n) ω := by
      dsimp only [U]
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      have hsplit : ∑ r ∈ Finset.range (mHi s n), (arWeightedStateProj w θSeq Φ₀ ε n r ω) ^ 2 =
          (∑ r ∈ Finset.range (mLo s n), (arWeightedStateProj w θSeq Φ₀ ε n r ω) ^ 2) +
            ∑ r ∈ Finset.Ico (mLo s n) (mHi s n),
              (arWeightedStateProj w θSeq Φ₀ ε n r ω) ^ 2 :=
        (Finset.sum_range_add_sum_Ico _ (hmLo_le.trans hj_lt_mHi.le)).symm
      rw [hsplit, add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun r ↦ (arWeightedStateProj w θSeq Φ₀ ε n r ω) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_Ico.mpr ⟨hmLo_le, hj_lt_mHi⟩)
    refine ⟨s, hs_lt, ?_⟩
    have hdiff_gt : η / 2 < (U n (mHi s n) ω - U n (mLo s n) ω) - τSq / (K' : ℝ) := by linarith
    exact hdiff_gt.le.trans (le_abs_self _)
  have hunion_le :
      P.real (⋃ s ∈ Finset.range K',
        {ω | η / 2 ≤ |(U n (mHi s n) ω - U n (mLo s n) ω) - τSq / (K' : ℝ)|}) ≤
      ∑ s ∈ Finset.range K',
        P.real {ω | η / 2 ≤ |(U n (mHi s n) ω - U n (mLo s n) ω) - τSq / (K' : ℝ)|} := by
    induction Finset.range K' using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
  exact (measureReal_mono hsub (h₂ := measure_ne_top P _)).trans hunion_le

private lemma condExp_sq_noise_tail_ae_eq {p : ℕ} [NeZero p] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (n j : ℕ) (B : ℝ) :
    P[fun ω' ↦ (ε (j + 1) ω') ^ 2 * Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω' |
      arFiltration Φ₀ ε n j] =ᵐ[P]
    fun _ ↦ ∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P := by
  let f : Ω → ℝ := fun ω' ↦ (ε (j + 1) ω') ^ 2 * Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω'
  have hm_f : Measurable f :=
    (hNoise.measurable_noise j).pow_const 2 |>.mul
      (measurable_const.indicator
        (measurableSet_lt (measurable_const : Measurable (fun _ : Ω ↦ B))
          (continuous_abs.measurable.comp (hNoise.measurable_noise j))))
  have hmeas_ar : @arFiltration p Ω mΩ Φ₀ ε n j =
      MeasurableSpace.comap
        (fun ω ↦ (Φ₀ n ω, fun l : Fin j ↦ ε (l.val + 1) ω)) inferInstance :=
    arFiltration_apply_of_measurable (hNoise.measurable_init n)
      fun l _ ↦ hNoise.measurable_noise l
  have hind_tail : IndepFun (fun ω ↦ (Φ₀ n ω, fun l : Fin j ↦ ε (l.val + 1) ω)) f P := by
    have hm_sub : MeasurableSpace.comap f inferInstance ≤
        MeasurableSpace.comap (ε (j + 1)) inferInstance := by
      have hcomp : f = (fun x : ℝ ↦ x ^ 2 * Set.indicator {y : ℝ | B < |y|} 1 x) ∘ ε (j + 1) := by
        ext ω'; simp [f, Set.indicator]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_id.pow_const 2).mul
          (measurable_const.indicator
            (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ ↦ B))
              continuous_abs.measurable))).comap_le
    exact indep_of_indep_of_le (hNoise.indepFun_init_prefix_noise_succ n j) le_rfl hm_sub
  have hf_m₁ : StronglyMeasurable[MeasurableSpace.comap f inferInstance] f :=
    continuous_id.stronglyMeasurable.comp_measurable (comap_measurable f)
  have hind_m₁ : Indep (MeasurableSpace.comap f inferInstance)
      (@arFiltration p Ω mΩ Φ₀ ε n j) P := by
    rw [hmeas_ar]; exact hind_tail.symm
  have hc := condExp_indep_eq (m₁ := MeasurableSpace.comap f inferInstance)
    (m₂ := @arFiltration p Ω mΩ Φ₀ ε n j) hm_f.comap_le
    ((@arFiltration p Ω mΩ Φ₀ ε n).le j) hf_m₁ hind_m₁
  have hid_int :
      (∫ ω', f ω' ∂P) =
      ∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P := by
    let g : ℝ → ℝ := fun x ↦ x ^ 2 * Set.indicator {y : ℝ | B < |y|} 1 x
    have hg_meas : Measurable g := (measurable_id.pow_const 2).mul
      (measurable_const.indicator
        (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ ↦ B))
          continuous_abs.measurable))
    exact ((hNoise.ident_noise j).comp hg_meas).integral_eq
  filter_upwards [hc] with ω hω
  exact hω.trans hid_int

/-- **Conditional Lindeberg condition for weighted state projections** (`\label{Lindeberg}`):
under `IsNearlyUnstableNoise` and proportional-horizon convergence of the weighted empirical Gram
quadratic form to `r * τSq`, `arWeightedMartDiff w θSeq Φ₀ ε` satisfies `IsCondLindebergArray`. -/
theorem isCondLindebergArray_arWeightedMartDiff {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Fin p → ℝ} {θSeq : ℕ → Fin p → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq τSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (hτ : 0 ≤ τSq)
    (hHoriz : ∀ {m : ℕ → ℕ} {r : ℝ}, 0 < r →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 r) →
      ∀ {δ : ℝ}, 0 < δ →
        Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
          |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n),
            (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) - r * τSq|})
          atTop (𝓝 0)) :
    IsCondLindebergArray (arWeightedMartDiff w θSeq Φ₀ ε)
      (arFiltration Φ₀ ε) id (fun _ ↦ P) := by
  rw [isCondLindebergArray_iff]
  intro ε₀ hε₀ δ hδ
  -- Tail truncation of `𝔼[(ε 1)² 1_{|ε 1| > B}] → 0` as `B → ∞`
  have htail_eps : Tendsto (fun B : ℝ ↦
      ∫ ω, (ε 1 ω) ^ 2 * Set.indicator {ω' | B < |ε 1 ω'|} 1 ω ∂P) atTop (𝓝 0) := by
    have hdom : Integrable (fun ω ↦ (ε 1 ω) ^ 2) P := hNoise.integrable_sq_noise_succ 0
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_filter_of_dominated_convergence
      (ι := ℝ) (F := fun B : ℝ ↦ fun ω ↦ (ε 1 ω) ^ 2 * Set.indicator {ω' | B < |ε 1 ω'|} 1 ω)
      (f := fun _ ↦ (0 : ℝ)) (l := (atTop : Filter ℝ)) (fun ω ↦ (ε 1 ω) ^ 2)
      ?_ (Eventually.of_forall fun _ ↦ Eventually.of_forall fun ω ↦ ?_) hdom
      (Eventually.of_forall fun ω ↦ ?_)
    · refine Eventually.of_forall fun B ↦ ?_
      have hsB : MeasurableSet {ω' : Ω | B < |ε 1 ω'|} :=
        measurableSet_lt (measurable_const : Measurable (fun _ : Ω ↦ B))
          (continuous_abs.measurable.comp (hNoise.measurable_noise 0))
      have hm_B : Measurable (fun ω ↦ (ε 1 ω) ^ 2 * Set.indicator {ω' | B < |ε 1 ω'|} 1 ω) :=
        ((hNoise.measurable_noise 0).pow_const 2).mul (measurable_const.indicator hsB)
      exact hm_B.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      exact mul_le_of_le_one_right (sq_nonneg _) (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
    · rw [Metric.tendsto_nhds]
      intro eps heps
      filter_upwards [eventually_gt_atTop |ε 1 ω|] with B hB
      have hnot : ω ∉ {ω' | B < |ε 1 ω'|} := by
        simp only [Set.mem_ofPred_eq, not_lt]; exact hB.le
      simp [Set.indicator_of_notMem hnot, heps]
  let M_tot : ℝ := τSq + 1
  have hM_tot : 0 < M_tot := by dsimp [M_tot]; linarith
  have hB_thresh : ∃ B : ℝ, 0 < B ∧
      M_tot * (∫ ω, (ε 1 ω) ^ 2 * Set.indicator {ω' | B < |ε 1 ω'|} 1 ω ∂P) < δ := by
    obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp htail_eps) (δ / M_tot) (div_pos hδ hM_tot))
    let B : ℝ := max B₀ 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
    have h1 := hB₀ B (le_max_left B₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))] at h1
    refine ⟨B, hB, ?_⟩
    exact (mul_lt_mul_of_pos_left h1 hM_tot).trans_eq (mul_div_cancel₀ δ hM_tot.ne')
  obtain ⟨B, hB, hM_int_lt⟩ := hB_thresh
  let η : ℝ := (ε₀ / B) ^ 2
  have hη : 0 < η := sq_pos_of_pos (div_pos hε₀ hB)
  have htot_lim :
      Tendsto (fun n : ℕ ↦ P.real {ω | (1 : ℝ) ≤
        |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) - 1 * τSq|})
        atTop (𝓝 0) := by
    have hid : Tendsto (fun n : ℕ ↦ ((id n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (n : ℝ) = 1 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_self (Nat.cast_pos.mpr hn).ne'
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact hHoriz zero_lt_one hid zero_lt_one
  have hmax_lim := tendsto_measureReal_exists_weightedStateProj_sq_ge hHoriz hη
  have hsum_prob : Tendsto (fun n : ℕ ↦
      P.real {ω | (1 : ℝ) ≤
        |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) - 1 * τSq|} +
      P.real {ω | ∃ j ∈ Finset.range n,
        η ≤ (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2})
      atTop (𝓝 0) := by
    simpa only [add_zero] using htot_lim.add hmax_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_prob
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- For each `j < n`, bound `condExp` on `{ω | (n : ℝ)⁻¹ * (arWeightedStateProj ... j ω) ^ 2 ≤ η}`
  have hae_j : ∀ j ∈ Finset.range n, ∀ᵐ ω ∂P,
      ({ω' | (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2 ≤ η}.indicator
          (1 : Ω → ℝ) ω) *
        (P[fun ω' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 *
          Set.indicator {ω'' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω''|} 1 ω' |
          arFiltration Φ₀ ε n j] ω) ≤
      ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) *
        (∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P) := by
    intro j _
    let Aset : Set Ω := {ω' | (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2 ≤ η}
    have hsm_proj := stronglyMeasurable_arWeightedStateProj hNoise w θSeq n j
    have hA_meas : MeasurableSet[arFiltration Φ₀ ε n j] Aset :=
      measurableSet_le (measurable_const.mul (hsm_proj.measurable.pow_const 2)) measurable_const
    have hind_meas : StronglyMeasurable[arFiltration Φ₀ ε n j] (Aset.indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_const.indicator hA_meas
    have hmem_j := memLp_two_arWeightedMartDiff hNoise w θSeq n j
    have hm_diff : Measurable (arWeightedMartDiff w θSeq Φ₀ ε n j) := by
      have heq : arWeightedMartDiff w θSeq Φ₀ ε n j =
          fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω * ε (j + 1) ω) :=
        rfl
      rw [heq]
      exact measurable_const.mul
        (((hsm_proj.mono ((arFiltration Φ₀ ε n).le j)).measurable).mul (hNoise.measurable_noise j))
    have hm_lhs : Measurable (fun ω' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 *
        Set.indicator {ω'' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω''|} 1 ω') :=
      (hm_diff.pow_const 2).mul
        (measurable_const.indicator
          (measurableSet_lt measurable_const (continuous_abs.measurable.comp hm_diff)))
    have hint_lhs : Integrable (fun ω' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 *
        Set.indicator {ω'' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω''|} 1 ω') P := by
      refine Integrable.mono' hmem_j.integrable_sq hm_lhs.aestronglyMeasurable
        (Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      exact mul_le_of_le_one_right (sq_nonneg _) (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
    have hint_prod : Integrable (fun ω' ↦ Aset.indicator (1 : Ω → ℝ) ω' *
        ((arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 *
          Set.indicator {ω'' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω''|} 1 ω')) P := by
      refine Integrable.mono' hint_lhs
        ((hind_meas.mono ((arFiltration Φ₀ ε n).le j)).aestronglyMeasurable.mul
          hint_lhs.aestronglyMeasurable)
        (Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))]
      exact mul_le_of_le_one_left
        (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
    have hm_eps_tail : Measurable (fun ω' ↦
        (ε (j + 1) ω') ^ 2 * Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω') :=
      (hNoise.measurable_noise j).pow_const 2 |>.mul
        (measurable_const.indicator
          (measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (hNoise.measurable_noise j))))
    have hint_eps_tail : Integrable (fun ω' ↦
        (ε (j + 1) ω') ^ 2 * Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω') P := by
      refine Integrable.mono' (hNoise.integrable_sq_noise_succ j) hm_eps_tail.aestronglyMeasurable
        (Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      exact mul_le_of_le_one_right (sq_nonneg _) (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
    have hint_rhs : Integrable (fun ω' ↦
        ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) *
          ((ε (j + 1) ω') ^ 2 * Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω')) P := by
      refine Integrable.mono' (hmem_j.integrable_sq)
        (((hsm_proj.mono ((arFiltration Φ₀ ε n).le j)).measurable.pow_const 2 |>.const_mul _ |>.mul
          hm_eps_tail).aestronglyMeasurable)
        (Eventually.of_forall fun ω' ↦ ?_)
      have hsq_eq : (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 =
          ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) * (ε (j + 1) ω') ^ 2 := by
        simp only [arWeightedMartDiff, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; ring
      have hnn : 0 ≤ ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) *
          ((ε (j + 1) ω') ^ 2 * Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω') :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, hsq_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (sq_nonneg _) (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _))
        (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
    have hpt : ∀ ω',
        Aset.indicator (1 : Ω → ℝ) ω' *
          ((arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 *
            Set.indicator {ω'' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω''|} 1 ω') ≤
        ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) *
          ((ε (j + 1) ω') ^ 2 * Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω') := by
      intro ω'
      by_cases hA : ω' ∈ Aset
      · simp only [Aset, Set.mem_ofPred_eq] at hA
        rw [Set.indicator_of_mem hA, Pi.one_apply, one_mul]
        have hsq_eq : (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 =
            ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) * (ε (j + 1) ω') ^ 2 := by
          simp only [arWeightedMartDiff, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; ring
        rw [hsq_eq, mul_assoc]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
        by_cases hbig : ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω'|
        · rw [Set.indicator_of_mem hbig, Pi.one_apply]
          have hbig_eps : B < |ε (j + 1) ω'| := by
            have hsq_gt : ε₀ ^ 2 <
                ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) *
                  (ε (j + 1) ω') ^ 2 := by
              rw [← hsq_eq]
              exact (sq_lt_sq (a := ε₀) (b := arWeightedMartDiff w θSeq Φ₀ ε n j ω')).mpr
                (by rwa [abs_of_pos hε₀])
            have hη_gt : ε₀ ^ 2 < η * (ε (j + 1) ω') ^ 2 :=
              hsq_gt.trans_le (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
            have hB_sq : B ^ 2 < (ε (j + 1) ω') ^ 2 := by
              dsimp only [η] at hη_gt
              rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hB)] at hη_gt
              nlinarith [sq_pos_of_pos hε₀]
            have hlt_abs : |B| < |ε (j + 1) ω'| := sq_lt_sq.mp hB_sq
            rwa [abs_of_pos hB] at hlt_abs
          rw [Set.indicator_of_mem hbig_eps, Pi.one_apply]
        · rw [Set.indicator_of_notMem hbig]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · rw [Set.indicator_of_notMem hA, zero_mul]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    have hpull1 := condExp_mul_of_stronglyMeasurable_left (μ := P) hind_meas hint_prod hint_lhs
    have hmono := condExp_mono (m := arFiltration Φ₀ ε n j) hint_prod hint_rhs
      (Eventually.of_forall hpt)
    have hsm_quad : StronglyMeasurable[arFiltration Φ₀ ε n j]
        (fun ω' ↦ (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) :=
      ((hsm_proj.measurable.pow_const 2).const_mul (n : ℝ)⁻¹).stronglyMeasurable
    have hpull2 := condExp_mul_of_stronglyMeasurable_left (μ := P) hsm_quad hint_rhs hint_eps_tail
    have hcond_indep := condExp_sq_noise_tail_ae_eq hNoise n j B
    filter_upwards [hpull1, hmono, hpull2, hcond_indep] with ω hp1 hm hp2 hi
    simp only [Pi.mul_apply] at hp1 hm hp2
    calc
      Aset.indicator (1 : Ω → ℝ) ω *
          (P[fun ω' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 *
            Set.indicator {ω'' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω''|} 1 ω' |
            arFiltration Φ₀ ε n j] ω)
        = P[Aset.indicator (1 : Ω → ℝ) * fun ω' ↦
            (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 *
              Set.indicator {ω'' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω''|} 1 ω' |
            arFiltration Φ₀ ε n j] ω := hp1.symm
      _ ≤ P[fun ω' ↦ ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2) *
            ((ε (j + 1) ω') ^ 2 * Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω') |
            arFiltration Φ₀ ε n j] ω := hm
      _ = ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) *
            (P[fun ω' ↦ (ε (j + 1) ω') ^ 2 *
              Set.indicator {ω'' | B < |ε (j + 1) ω''|} 1 ω' |
              arFiltration Φ₀ ε n j] ω) := hp2
      _ = ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) *
            (∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P) := by
          rw [hi]
  -- Combine `P`-a.e. bounds across `j ∈ Finset.range n`
  have hae_all : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
      ({ω' | (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2 ≤ η}.indicator
          (1 : Ω → ℝ) ω) *
        (P[fun ω' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 *
          Set.indicator {ω'' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω''|} 1 ω' |
          arFiltration Φ₀ ε n j] ω) ≤
      ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) *
        (∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P) :=
    ae_ball_iff (Finset.countable_toSet _) |>.mpr hae_j
  let S₁ : Set Ω := {ω | (1 : ℝ) ≤
    |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) - 1 * τSq|}
  let S₂ : Set Ω := {ω | ∃ j ∈ Finset.range n,
    η ≤ (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2}
  have hsub_ae : ∀ᵐ ω ∂P,
      ω ∈ {ω' | δ ≤ ∑ j ∈ Finset.range n,
        (P[fun ω'' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω'') ^ 2 *
          Set.indicator {ω''' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω'''|} 1 ω'' |
          arFiltration Φ₀ ε n j] ω')} →
      ω ∈ S₁ ∪ S₂ := by
    filter_upwards [hae_all] with ω hω_j hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) - 1 * τSq| < 1 := lt_of_not_ge hnot.1
    have h2 : ∀ j ∈ Finset.range n,
        (n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2 < η := by
      intro j hj
      by_contra hge
      push Not at hge
      exact hnot.2 ⟨j, hj, hge⟩
    have htot_le : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2 ≤ M_tot := by
      have habs := abs_lt.mp h1
      dsimp only [M_tot]; linarith
    have hsum_le :
        (∑ j ∈ Finset.range n,
          (P[fun ω'' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω'') ^ 2 *
            Set.indicator {ω''' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω'''|} 1 ω'' |
            arFiltration Φ₀ ε n j] ω)) ≤
        M_tot * (∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P) := by
      calc
        (∑ j ∈ Finset.range n,
            (P[fun ω'' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω'') ^ 2 *
              Set.indicator {ω''' | ε₀ < |arWeightedMartDiff w θSeq Φ₀ ε n j ω'''|} 1 ω'' |
              arFiltration Φ₀ ε n j] ω))
          ≤ ∑ j ∈ Finset.range n,
              ((n : ℝ)⁻¹ * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) *
                (∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hmemA : ω ∈ {ω' | (n : ℝ)⁻¹ *
                  (arWeightedStateProj w θSeq Φ₀ ε n j ω') ^ 2 ≤ η} := (h2 j hj).le
              have hj_bound := hω_j j hj
              rw [Set.indicator_of_mem hmemA, Pi.one_apply, one_mul] at hj_bound
              exact hj_bound
        _ = ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
              (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) *
              (∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P) := by
              rw [← Finset.sum_mul, Finset.mul_sum]
        _ ≤ M_tot * (∫ ω', (ε 1 ω') ^ 2 * Set.indicator {ω'' | B < |ε 1 ω''|} 1 ω' ∂P) :=
              mul_le_mul_of_nonneg_right htot_le (integral_nonneg fun ω' ↦
                mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    linarith [hsum_le, hM_int_lt]
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans
    (measureReal_union_le S₁ S₂)

/-- **Univariate martingale array CLT for weighted sums** (`\label{CvgMartCompl}`, eq. `(3.24)`):
under `IsNearlyUnstableNoise` and proportional-horizon convergence of the weighted empirical Gram
quadratic form to `r * τSq`, `arWeightedMartSum w θSeq Φ₀ ε n` converges in distribution to
`gaussianReal 0 ⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ⟩`. -/
theorem tendstoInDistribution_arWeightedMartSum {p : ℕ} [NeZero p] {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {w : ℕ → Fin p → ℝ} {θSeq : ℕ → Fin p → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq τSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (hτ : 0 ≤ τSq)
    (hHoriz : ∀ {m : ℕ → ℕ} {r : ℝ}, 0 < r →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 r) →
      ∀ {δ : ℝ}, 0 < δ →
        Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
          |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n),
            (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) - r * τSq|})
          atTop (𝓝 0))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ⟩) P') :
    TendstoInDistribution (arWeightedMartSum w θSeq Φ₀ ε) atTop Z (fun _ ↦ P) P' := by
  have hmda := isMartingaleDiffArray_arWeightedMartDiff hNoise w θSeq
  have hlind := isCondLindebergArray_arWeightedMartDiff hNoise hτ hHoriz
  have hquad : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
        |rowPredictableQuadVar (arWeightedMartDiff w θSeq Φ₀ ε) (arFiltration Φ₀ ε)
          id (fun _ ↦ P) n ω -
        (⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ⟩ : ℝ≥0)|}) atTop (𝓝 0) := by
    intro δ hδ
    have hid : Tendsto (fun n : ℕ ↦ ((id n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (n : ℝ) = 1 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_self (Nat.cast_pos.mpr hn).ne'
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have h1 := hHoriz zero_lt_one hid (div_pos hδ hNoise.σSq_pos)
    refine h1.congr fun n ↦ ?_
    refine measureReal_congr ?_
    have hae_j : ∀ j ∈ Finset.range n,
        P[fun ω' ↦ (arWeightedMartDiff w θSeq Φ₀ ε n j ω') ^ 2 | arFiltration Φ₀ ε n j] =ᵐ[P]
          fun ω ↦ (n : ℝ)⁻¹ * (σSq * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) :=
      fun j _ ↦ condExp_sq_arWeightedMartDiff_ae_eq hNoise w θSeq n j
    have hae_sum := ae_ball_iff (Finset.countable_toSet _) |>.mpr hae_j
    filter_upwards [hae_sum] with ω hω
    simp only [rowPredictableQuadVar_def, id_eq]
    rw [Finset.sum_congr rfl fun j hj ↦ hω j hj, ← Finset.mul_sum,
      show (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, σSq * (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2 =
        σSq * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) by
        rw [← Finset.mul_sum]; ring,
      show σSq * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) -
        σSq * τSq =
        σSq * (((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (arWeightedStateProj w θSeq Φ₀ ε n j ω) ^ 2) -
          1 * τSq) by ring,
      abs_mul, abs_of_pos hNoise.σSq_pos, div_le_iff₀' hNoise.σSq_pos]
  exact hmda.tendstoInDistribution_sum_of_condLindeberg hquad hlind hZ

end WeightedArrayCLT

end Papers.arxiv_2211_03385

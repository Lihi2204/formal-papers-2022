module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bisewski and Grigori Jasnovidov,
   "On the speed of convergence of Piterbarg constants", arXiv:2209.13972v1,
   https://arxiv.org/abs/2209.13972. Original paper copyright (c) 2022 Krzysztof Bisewski and
   Grigori Jasnovidov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode for the
   disclaimer of warranties in Section 5). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See Papers/arxiv_2209_13972/README.md for full attribution details. -/

public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
public import PaperLib.Probability.Gaussian.Extreme.FbmIncrements
public import Papers.arxiv_2209_13972.Defs

import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Fractional Brownian Motion Modulus of Continuity (`arXiv:2209.13972v1`, Lemma 3.2)

This module formalizes under standard Lean axioms the Dudley metric-entropy supremum bounds and
the uniform modulus-of-continuity `L^p` moment bound (Lemma 3.2, ) of Krzysztof
Bisewski and Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*
(`arXiv:2209.13972v1`, Section 3):

1. **Dudley unit-interval supremum bounds for two-sided fBM**: equips `[0, 1]` with the
   `α / 2`-Hölder metric `|t - s| ^ (α / 2)` (`0 < α ≤ 2`), verifies finiteness of the extended
   Dudley entropy integral, and deduces uniform sub-Gaussian tail and `L^p` bounds for
   `sup_{t ∈ [0, 1]} |B_α(t)|`.
2. **Modulus of continuity `L^p` moment bound (Lemma 3.2, )**: proves via
   rescaling, stationary increments, overlapping subinterval covering, and union bounds that for
   all `p, T > 0` and `α ∈ (0, 2)`,
   `E[sup_{t, s ∈ [0, T], |t - s| ≤ δ} |B_α(t) - B_α(s)|^p]^{1/p} ≤ C δ^{α/2} √|ln(δ / T)|`
   for all `0 < δ < T / 4` (with `C > 0` independent of `T, B, P, δ`).

## Main declarations

* `Papers.arxiv_2209_13972.FbmHolderIcc`,
  `Papers.arxiv_2209_13972.exists_fbm_unit_sup_bounds`.
* `Papers.arxiv_2209_13972.fbmModulus`,
  `Papers.arxiv_2209_13972.fbmModulus_def`,
  `Papers.arxiv_2209_13972.fbmModulus_nonneg`,
  `Papers.arxiv_2209_13972.fbmModulus_eq_rpow_mul`,
  `Papers.arxiv_2209_13972.aemeasurable_fbmModulus`,
  `Papers.arxiv_2209_13972.exists_const_rpow_integral_fbmModulus_le_of_lt_quarter`,
  `Papers.arxiv_2209_13972.exists_const_rpow_integral_fbmModulus_le`,
  `Papers.arxiv_2209_13972.not_literal_lemma_3_2_log_abs_inside`.

## Source correspondence

* `speed_of_convergence_piterbarg_01_11_2022.tex`
  (`arXiv:2209.13972v1`):
  * Lemma 3.2 (, lines 322–349): `fbmModulus`, `aemeasurable_fbmModulus`,
    `exists_const_rpow_integral_fbmModulus_le_of_lt_quarter`,
    `exists_const_rpow_integral_fbmModulus_le`, and Case-1 counterexample
    `not_literal_lemma_3_2_log_abs_inside` for the literal `\sqrt{\ln(|\delta/T|)}` at line 328.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Real Topology

namespace Papers.arxiv_2209_13972

/-! ### 1. Hölder Metric Space on `[0, 1]` and Dudley Supremum Bounds -/

section DudleyFbmUnit

/-- The compact interval `[0, 1]` equipped with the `α / 2`-Hölder metric
`dist x y = |(x : ℝ) - (y : ℝ)| ^ (α / 2)` for `0 < α ≤ 2`. -/
@[ext]
structure FbmHolderIcc (α : ℝ) where
  /-- Underlying point in `[0, 1]`. -/
  val : Set.Icc (0 : ℝ) 1

namespace FbmHolderIcc

/-- Constructor from a real number in `[0, 1]`. -/
def ofReal (α : ℝ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : FbmHolderIcc α := ⟨⟨x, hx⟩⟩

instance (α : ℝ) : Nonempty (FbmHolderIcc α) := ⟨⟨⟨0, le_rfl, zero_le_one⟩⟩⟩

noncomputable instance instDist (α : ℝ) : Dist (FbmHolderIcc α) where
  dist x y := |(x.val : ℝ) - (y.val : ℝ)| ^ (α / 2)

theorem dist_def (α : ℝ) (x y : FbmHolderIcc α) :
    dist x y = |(x.val : ℝ) - (y.val : ℝ)| ^ (α / 2) := rfl

/-- Pseudo-metric space structure on `[0, 1]` induced by `|x - y| ^ (α / 2)` for `0 < α ≤ 2`. -/
@[instance_reducible]
noncomputable def pseudoMetricSpace {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    PseudoMetricSpace (FbmHolderIcc α) where
  dist_self x := by simp [dist_def, Real.zero_rpow (half_pos hα0).ne']
  dist_comm x y := by simp [dist_def, abs_sub_comm]
  dist_triangle x y z := by
    simp only [dist_def]
    have htri : |(x.val : ℝ) - (z.val : ℝ)| ≤
        |(x.val : ℝ) - (y.val : ℝ)| + |(y.val : ℝ) - (z.val : ℝ)| := abs_sub_le _ _ _
    have hmono := Real.rpow_le_rpow (abs_nonneg _) htri (half_pos hα0).le
    exact hmono.trans (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _)
      (half_pos hα0).le (by linarith : α / 2 ≤ 1))

theorem diam_univ_le_one {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    @Metric.diam (FbmHolderIcc α) (pseudoMetricSpace hα0 hα2) Set.univ ≤ 1 := by
  let _ : PseudoMetricSpace (FbmHolderIcc α) := pseudoMetricSpace hα0 hα2
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
  change |(x.val : ℝ) - (y.val : ℝ)| ^ (α / 2) ≤ 1
  have habs : |(x.val : ℝ) - (y.val : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [x.val.2.1, x.val.2.2, y.val.2.1, y.val.2.2]
  exact Real.rpow_le_one (abs_nonneg _) habs (half_pos hα0).le

/-- Extended Dudley entropy integral of `FbmHolderIcc α` on `(0, 1]` is finite. -/
theorem dudleyEntropyLinteg_lt_top {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    @dudleyEntropyLinteg (FbmHolderIcc α) (pseudoMetricSpace hα0 hα2) Set.univ 1 < ⊤ := by
  let pm := pseudoMetricSpace hα0 hα2
  let _ : PseudoMetricSpace (FbmHolderIcc α) := pm
  have hcov : ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) 1 →
      (@metricEntropy (FbmHolderIcc α) pm Set.univ ε) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (√(4 / α) * ε ^ (-(1 / 2 : ℝ))) := fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1
    let n : ℕ := Nat.floor (ε ^ (-(2 / α))) + 1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hinv_le : ((n : ℝ)⁻¹) ^ (α / 2) ≤ ε := by
      have h1 : ε ^ (-(2 / α)) < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one (ε ^ (-(2 / α)))
      have h2 : (n : ℝ)⁻¹ ≤ ε ^ (2 / α) := by
        rw [Real.rpow_neg hε0.le] at h1
        exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hε0 _) h1.le
      calc ((n : ℝ)⁻¹) ^ (α / 2)
          ≤ (ε ^ (2 / α)) ^ (α / 2) := Real.rpow_le_rpow (by positivity) h2 (half_pos hα0).le
        _ = ε := by
            rw [← Real.rpow_mul hε0.le, show (2 / α) * (α / 2) = 1 by field_simp [hα0.ne'],
              Real.rpow_one]
    have hn_le : (n : ℝ) + 1 ≤ 3 * ε ^ (-(2 / α)) := by
      have hfl : (Nat.floor (ε ^ (-(2 / α))) : ℝ) ≤ ε ^ (-(2 / α)) :=
        Nat.floor_le (Real.rpow_nonneg hε0.le _)
      have h1 : (1 : ℝ) ≤ ε ^ (-(2 / α)) := by
        rw [Real.rpow_neg hε0.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
          (Real.rpow_le_one hε0.le hε.2 (by positivity))
      simp only [n]; push_cast; linarith
    let grid : Fin (n + 1) → FbmHolderIcc α := fun k ↦
      ⟨⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩⟩
    have hcover : Metric.IsCover (Real.toNNReal ε) Set.univ (Set.range grid) := fun x _ ↦ by
      let k : ℕ := min (Nat.floor ((n : ℝ) * (x.val : ℝ))) n
      have hk_lt : k < n + 1 := Nat.lt_succ_of_le (min_le_right _ _)
      refine ⟨grid ⟨k, hk_lt⟩, ⟨⟨k, hk_lt⟩, rfl⟩, ?_⟩
      change edist x (grid ⟨k, hk_lt⟩) ≤ (Real.toNNReal ε : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      change |(x.val : ℝ) - ((grid ⟨k, hk_lt⟩).val : ℝ)| ^ (α / 2) ≤ ε
      have hk_le_nx : (k : ℝ) ≤ (n : ℝ) * (x.val : ℝ) := by
        rcases le_or_gt (Nat.floor ((n : ℝ) * (x.val : ℝ))) n with hle | hgt
        · simpa [k, min_eq_left hle] using Nat.floor_le (mul_nonneg hn_pos.le x.val.2.1)
        · have : (n : ℝ) < (Nat.floor ((n : ℝ) * (x.val : ℝ)) : ℝ) := by exact_mod_cast hgt
          simp only [k, min_eq_right hgt.le]
          linarith [Nat.floor_le (mul_nonneg hn_pos.le x.val.2.1)]
      have hnx_le_k1 : (n : ℝ) * (x.val : ℝ) ≤ (k : ℝ) + 1 := by
        rcases le_or_gt (Nat.floor ((n : ℝ) * (x.val : ℝ))) n with hle | hgt
        · simp only [k, min_eq_left hle]; exact (Nat.lt_floor_add_one ((n : ℝ) * (x.val : ℝ))).le
        · simp only [k, min_eq_right hgt.le]; nlinarith [x.val.2.2]
      have hsub_nn : 0 ≤ (x.val : ℝ) - (k : ℝ) / (n : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hn_pos]; linarith
      have hsub_le : (x.val : ℝ) - (k : ℝ) / (n : ℝ) ≤ (n : ℝ)⁻¹ := by
        rw [inv_eq_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]; linarith
      rw [abs_of_nonneg hsub_nn]
      exact (Real.rpow_le_rpow hsub_nn hsub_le (half_pos hα0).le).trans hinv_le
    have hcov_le : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set (FbmHolderIcc α)) ≤
        (n + 1 : ℕ) :=
      (Metric.IsCover.coveringNumber_le_encard (Set.subset_univ _) hcover).trans <| by
        rw [← Set.image_univ]; exact (Set.encard_image_le grid Set.univ).trans_eq (by simp)
    have hcov_ne : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set (FbmHolderIcc α)) ≠ ⊤ :=
      (hcov_le.trans_lt (ENat.natCast_lt_top (n + 1))).ne
    have hmetric_eq :
        (@metricEntropy (FbmHolderIcc α) pm (Set.univ : Set (FbmHolderIcc α)) ε) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (√(Real.log
            ((Metric.coveringNumber (Real.toNNReal ε)
              (Set.univ : Set (FbmHolderIcc α))).toNat : ℝ))) := by
      rw [metricEntropy_eq_ofReal_log hcov_ne,
        ENNReal.ofReal_rpow_of_nonneg (Real.log_natCast_nonneg _) (by norm_num), Real.sqrt_eq_rpow]
    rw [hmetric_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have htoNat : ((Metric.coveringNumber (Real.toNNReal ε)
        (Set.univ : Set (FbmHolderIcc α))).toNat : ℝ) ≤ 3 * ε ^ (-(2 / α)) :=
      (by exact_mod_cast ((ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top _)).trans_eq
        (ENat.toNat_natCast _)) :
          ((Metric.coveringNumber (Real.toNNReal ε)
            (Set.univ : Set (FbmHolderIcc α))).toNat : ℝ) ≤ (n : ℝ) + 1).trans
        hn_le
    have hpos_cov : (0 : ℝ) < (Metric.coveringNumber (Real.toNNReal ε)
        (Set.univ : Set (FbmHolderIcc α))).toNat :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
        (Metric.coveringNumber_pos_iff.mpr Set.univ_nonempty).ne'
          ((ENat.natCast_toNat hcov_ne).symm.trans (by simp [h0])))
    have hlog_le : Real.log ((Metric.coveringNumber (Real.toNNReal ε)
        (Set.univ : Set (FbmHolderIcc α))).toNat : ℝ) ≤ (4 / α) * ε⁻¹ := by
      have hlog1 : Real.log ((Metric.coveringNumber (Real.toNNReal ε)
          (Set.univ : Set (FbmHolderIcc α))).toNat : ℝ) ≤ Real.log (3 * ε ^ (-(2 / α))) :=
        Real.log_le_log hpos_cov htoNat
      have hlog2 : Real.log (3 * ε ^ (-(2 / α))) =
          Real.log 3 + (2 / α) * Real.log (ε⁻¹) := by
        rw [Real.log_mul three_ne_zero (Real.rpow_pos_of_pos hε0 _).ne',
          Real.rpow_neg hε0.le, Real.log_inv, Real.log_rpow hε0, Real.log_inv]
        ring
      have hlog3 : Real.log 3 ≤ 2 :=
        (Real.log_le_iff_le_exp (by norm_num)).mpr (by
          have := Real.add_one_le_exp (2 : ℝ); linarith)
      have hlog_inv : Real.log (ε⁻¹) ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)
      have hinv_ge1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε.2
      have h1a : (1 : ℝ) ≤ 2 / α := (one_le_div hα0).mpr hα2
      have hprod_ge1 : (1 : ℝ) ≤ (2 / α) * ε⁻¹ := one_le_mul_of_one_le_of_one_le h1a hinv_ge1
      have hmul_log : (2 / α) * Real.log (ε⁻¹) ≤ (2 / α) * (ε⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hlog_inv (by positivity)
      rw [hlog2] at hlog1
      linarith [show (2 / α) * (ε⁻¹ - 1) = (2 / α) * ε⁻¹ - 2 / α by ring,
        show (4 / α) * ε⁻¹ = (2 / α) * ε⁻¹ + (2 / α) * ε⁻¹ by ring]
    exact (Real.sqrt_le_sqrt hlog_le).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.rpow_neg hε0.le, Real.sqrt_inv, ← Real.sqrt_eq_rpow]
  have hint : IntegrableOn (fun ε : ℝ ↦ √(4 / α) * ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul _
  refine (setLIntegral_mono' measurableSet_Ioc hcov).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
    fun ε hε ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _))]
  exact ENNReal.ofReal_lt_top

end FbmHolderIcc

private lemma hasSubgaussianMGF_of_hasLaw_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal 0 v) P) :
    HasSubgaussianMGF Y v P := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have h01 : HasLaw (fun x : ℝ ↦ (v : ℝ).sqrt * x) (gaussianReal 0 v) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1; · simp
    apply NNReal.coe_injective; simp [Real.sq_sqrt v.coe_nonneg]
  have hsub01 : HasSubgaussianMGF (fun x : ℝ ↦ (v : ℝ).sqrt * x) v (gaussianReal 0 1) := by
    have h0 : HasSubgaussianMGF (fun x : ℝ ↦ (v : ℝ).sqrt * x)
        (⟨(v : ℝ).sqrt ^ 2, sq_nonneg _⟩ * 1) (gaussianReal 0 1) := by
      simpa only [id_eq] using (hasSubgaussianMGF_of_hasLaw_gaussianReal
        ⟨measurable_id.aemeasurable, Measure.map_id⟩).const_mul (v : ℝ).sqrt
    convert h0 using 1
    exact Subtype.ext (by
      change (v : ℝ) = ((v : ℝ).sqrt ^ 2) * 1
      rw [mul_one, Real.sq_sqrt v.coe_nonneg])
  have hid_map : HasSubgaussianMGF id v (P.map Y) := by
    rw [hY.map_eq, ← h01.map_eq]
    exact (HasSubgaussianMGF.id_map_iff h01.aemeasurable).mpr hsub01
  exact (HasSubgaussianMGF.id_map_iff hY.aemeasurable).mp hid_map

private lemma exists_clean_fbm_modification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {B : ℝ → Ω → ℝ} (hB : IsTwoSidedFBM (α / 2) B P) :
    ∃ B₀ : ℝ → Ω → ℝ, IsTwoSidedFBM (α / 2) B₀ P ∧
      (∀ ω, Continuous (B₀ · ω)) ∧ (∀ t, Measurable (B₀ t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, B t ω = B₀ t ω := by
  classical
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)}
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∉ N₀ :=
    compl_mem_ae_iff.mpr ((measure_toMeasurable _).trans (ae_iff.mp hB.ae_continuous))
  let B₁ : ℝ → Ω → ℝ := fun t ω ↦ if ω ∈ N₀ then 0 else B t ω
  have hB₁_cont (ω : Ω) : Continuous (B₁ · ω) := by
    by_cases hω : ω ∈ N₀
    · simpa only [B₁, ite_eq_left hω] using continuous_const
    · have hc : Continuous (B · ω) := by by_contra hnc; exact hω (subset_toMeasurable P _ hnc)
      simpa only [B₁, ite_eq_right hω] using hc
  let f : Ω → C(ℝ, ℝ) := fun ω ↦ ⟨fun t ↦ B₁ t ω, hB₁_cont ω⟩
  have hf_ae : AEMeasurable f P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
      (hB.aemeasurable t).congr (hN₀_ae.mono fun _ hω ↦ (ite_eq_right hω).symm)
  let f' : Ω → C(ℝ, ℝ) := hf_ae.mk f
  let B₀ : ℝ → Ω → ℝ := fun t ω ↦ f' ω t
  have hB₀_cont (ω : Ω) : Continuous (B₀ · ω) := (f' ω).continuous
  have hB₀_meas (t : ℝ) : Measurable (B₀ t) :=
    (ContinuousMap.measurable_eval t).comp hf_ae.measurable_mk
  have hBB₀ : ∀ᵐ ω ∂P, ∀ t : ℝ, B t ω = B₀ t ω := by
    filter_upwards [hN₀_ae, hf_ae.ae_eq_mk] with ω h0 hmk t
    have hval : f ω t = f' ω t := congrFun (congrArg DFunLike.coe hmk) t
    change B t ω = f' ω t
    rw [← hval]; exact (ite_eq_right h0).symm
  exact ⟨B₀, hB.congr (fun t ↦ hBB₀.mono fun _ h ↦ h t) (Eventually.of_forall hB₀_cont),
    hB₀_cont, hB₀_meas, hBB₀⟩

/-- **Uniform Dudley unit-interval supremum bounds for two-sided fBM**: for `0 < α ≤ 2`, there exist
constants `K_sup > 0` and `K_lp > 0` depending only on `α` such that for any two-sided fractional
Brownian motion `B` with index `α` under `P`, `⨆ t : Set.Icc (0 : ℝ) 1, |B (t : ℝ) ω|` satisfies
sub-Gaussian tail and `√p`-linear `L^p` bounds. -/
theorem exists_fbm_unit_sup_bounds {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ K_sup > 0, ∃ K_lp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        (∀ u : ℝ, 0 ≤ u →
          P.real {ω | K_sup * (1 + u) ≤ ⨆ t : Set.Icc (0 : ℝ) 1, |B (t : ℝ) ω|} ≤
            4 * Real.exp (-u ^ 2 / 2)) ∧
        (∀ p : ℝ, 1 ≤ p →
          eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ) 1, |B (t : ℝ) ω|) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (K_lp * √p)) := by
  let pm := FbmHolderIcc.pseudoMetricSpace hα0 hα2
  let _ : PseudoMetricSpace (FbmHolderIcc α) := pm
  let I_ent : ℝ := (@dudleyEntropyLinteg (FbmHolderIcc α) pm Set.univ 1).toReal
  let D_diam : ℝ := @Metric.diam (FbmHolderIcc α) pm Set.univ
  refine ⟨dudleySupConst I_ent D_diam 1, dudleySupConst_pos I_ent D_diam 1,
    dudleyLpConst I_ent D_diam 1, dudleyLpConst_pos I_ent D_diam 1, ?_⟩
  intro Ω _ P B hB
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨B₀, hB₀, hB₀_cont, hB₀_meas, hBB₀⟩ := exists_clean_fbm_modification hB
  let X : FbmHolderIcc α → Ω → ℝ := fun x ω ↦ B₀ (x.val : ℝ) ω
  have hX_inc : @IsSubgaussianIncrementProcess (FbmHolderIcc α) Ω pm _ X 1 P := by
    refine ⟨fun x ↦ hB₀_meas (x.val : ℝ), fun x y ↦ ?_⟩
    have hlaw := hB₀.hasLaw_sub_div_two hα0.ne' (x.val : ℝ) (y.val : ℝ)
    have hv : ((1 * nndist x y) ^ 2 : ℝ≥0) =
        (|(x.val : ℝ) - (y.val : ℝ)| ^ α).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_one, one_mul, coe_nndist]
      change (|(x.val : ℝ) - (y.val : ℝ)| ^ (α / 2)) ^ 2 = _
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_natCast (|(x.val : ℝ) - (y.val : ℝ)| ^ (α / 2)) 2,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, div_mul_cancel₀ α two_ne_zero]
    rw [hv]; exact hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hlaw
  have hX_bdd : ∀ x : FbmHolderIcc α, HasSubgaussianMGF (X x) (1 ^ 2) P := fun x ↦ by
    have hlaw := hB₀.hasLaw_eval_div_two hα0.ne' (x.val : ℝ)
    have hsub := hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hlaw
    have hle : ((|(x.val : ℝ)| ^ α).toNNReal : ℝ) ≤ ((1 ^ 2 : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), NNReal.coe_pow, NNReal.coe_one,
        one_pow]
      have habs : |(x.val : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg x.val.2.1]; exact x.val.2.2
      exact Real.rpow_le_one (abs_nonneg _) habs hα0.le
    refine ⟨hsub.integrable_exp_mul, fun t ↦ (hsub.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg t)) zero_le_two
  have hsep_space : @TopologicalSpace.SeparableSpace (FbmHolderIcc α)
      pm.toUniformSpace.toTopologicalSpace := by
    let φ : Set.Icc (0 : ℝ) 1 → FbmHolderIcc α := fun t ↦ ⟨t⟩
    have hφ_cont : Continuous φ := by
      rw [continuous_iff_seqContinuous]; intro u a hua
      rw [tendsto_iff_dist_tendsto_zero]
      change Tendsto (fun n ↦ |((u n : Set.Icc (0 : ℝ) 1) : ℝ) - (a : ℝ)| ^ (α / 2)) atTop (𝓝 0)
      have habs : Tendsto (fun n ↦ |((u n : Set.Icc (0 : ℝ) 1) : ℝ) - (a : ℝ)|) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (continuous_subtype_val.continuousAt.tendsto.comp hua)
      have hcomp := (Real.continuous_rpow_const (half_pos hα0).le).continuousAt.tendsto.comp habs
      rw [Real.zero_rpow (half_pos hα0).ne'] at hcomp
      exact hcomp
    have hrange_eq : Set.range φ = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ ⟨x.val, rfl⟩
    refine TopologicalSpace.isSeparable_univ_iff.mp ?_
    rw [← hrange_eq]
    exact TopologicalSpace.isSeparable_range hφ_cont
  have hX_sep :
      @IsSeparableProcess (FbmHolderIcc α) Ω pm.toUniformSpace.toTopologicalSpace _ X P := by
    refine isSeparableProcess_of_ae_continuous (ae_of_all _ fun ω ↦ ?_)
    rw [continuous_iff_seqContinuous]; intro u a hua
    have habs_tend : Tendsto (fun n ↦ |((u n).val : ℝ) - (a.val : ℝ)|) atTop (𝓝 0) := by
      have hdist : Tendsto (fun n ↦ dist (u n) a) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hua
      have hpow : Tendsto (fun n ↦ (dist (u n) a) ^ (2 / α)) atTop (𝓝 ((0 : ℝ) ^ (2 / α))) :=
        (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 / α)).continuousAt.tendsto.comp
          hdist
      rw [Real.zero_rpow (by positivity)] at hpow
      refine hpow.congr fun n ↦ ?_
      change (|((u n).val : ℝ) - (a.val : ℝ)| ^ (α / 2)) ^ (2 / α) =
        |((u n).val : ℝ) - (a.val : ℝ)|
      rw [← Real.rpow_mul (abs_nonneg _), show α / 2 * (2 / α) = 1 by field_simp [hα0.ne'],
        Real.rpow_one]
    have hval_tend : Tendsto (fun n ↦ ((u n).val : ℝ)) atTop (𝓝 (a.val : ℝ)) :=
      tendsto_iff_dist_tendsto_zero.mpr habs_tend
    exact ((hB₀_cont ω).tendsto (a.val : ℝ)).comp hval_tend
  obtain ⟨_, htail, hlp, _⟩ := hX_inc.ae_continuous_and_bounds_of_isSeparableProcess
    (@FbmHolderIcc.dudleyEntropyLinteg_lt_top α hα0 hα2) hX_bdd hX_sep
  have hsup_eq : ∀ ω, (⨆ x : FbmHolderIcc α, |X x ω|) = ⨆ t : Set.Icc (0 : ℝ) 1, |B₀ (t : ℝ) ω| :=
    fun ω ↦ by
      refine le_antisymm (ciSup_le fun x ↦ ?_) (ciSup_le fun t ↦ ?_)
      · exact le_ciSup (by
          obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hB₀_cont ω).abs.continuousOn
          exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨t.1, t.2, rfl⟩⟩) x.val
      · exact le_ciSup (by
          obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hB₀_cont ω).abs.continuousOn
          exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨x.val.1, x.val.2, rfl⟩⟩) (⟨t⟩ : FbmHolderIcc α)
  have hae_sup : (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ) 1, |B (t : ℝ) ω|) =ᵐ[P]
      (fun ω ↦ ⨆ x : FbmHolderIcc α, |X x ω|) :=
    hBB₀.mono fun ω hω ↦ by
      dsimp only
      rw [hsup_eq ω]
      congr 1; ext t; exact congrArg abs (hω (t : ℝ))
  refine ⟨fun u hu ↦ ?_, fun p hp ↦ (eLpNorm_congr_ae hae_sup).trans_le (hlp p hp)⟩
  have hset_ae : {ω | dudleySupConst I_ent D_diam 1 * (1 + u) ≤
        ⨆ t : Set.Icc (0 : ℝ) 1, |B (t : ℝ) ω|} =ᵐ[P]
      {ω | dudleySupConst I_ent D_diam 1 * (1 + u) ≤ ⨆ x : FbmHolderIcc α, |X x ω|} :=
    hae_sup.mono fun ω (hω : (⨆ t : Set.Icc (0 : ℝ) 1, |B (t : ℝ) ω|) =
      ⨆ x : FbmHolderIcc α, |X x ω|) ↦ by simp only [Set.mem_ofPred_eq, hω]
  rw [measureReal_congr hset_ae]; exact htail u hu

end DudleyFbmUnit

/-! ### 2. Modulus of Continuity `L^p` Moment Bound (Lemma 3.2, ) -/

section FbmModulus

/-- Uniform oscillation of a process `B` on `[0, T]` at mesh `δ`:
`sup { |B t ω - B s ω| | t, s ∈ [0, T], |t - s| ≤ δ }`. -/
@[expose]
noncomputable def fbmModulus {Ω : Type*} (B : ℝ → Ω → ℝ) (T δ : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |B p.1 ω - B p.2 ω|) ''
    {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 T ∧ |p.1 - p.2| ≤ δ})

theorem fbmModulus_def {Ω : Type*} (B : ℝ → Ω → ℝ) (T δ : ℝ) (ω : Ω) :
    fbmModulus B T δ ω = sSup ((fun p : ℝ × ℝ ↦ |B p.1 ω - B p.2 ω|) ''
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 T ∧ |p.1 - p.2| ≤ δ}) := rfl

theorem fbmModulus_nonneg {Ω : Type*} (B : ℝ → Ω → ℝ) (T δ : ℝ) (ω : Ω) :
    0 ≤ fbmModulus B T δ ω := by
  rw [fbmModulus_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

private lemma sSup_image_mul_of_pos {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    sSup ((fun y : ℝ ↦ c * y) '' S) = c * sSup S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hbdd_iff : BddAbove ((fun y : ℝ ↦ c * y) '' S) ↔ BddAbove S := by
      refine ⟨fun ⟨M, hM⟩ ↦ ⟨M / c, fun y hy ↦ (le_div_iff₀' hc).mpr (hM ⟨y, hy, rfl⟩)⟩,
        fun ⟨M, hM⟩ ↦ ⟨c * M, by
          rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hy) hc.le⟩⟩
    by_cases hbdd : BddAbove S
    · have hbdd' := hbdd_iff.mpr hbdd
      refine le_antisymm (csSup_le (hne.image _) ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hc.le
      · rw [← le_div_iff₀' hc]
        refine csSup_le hne fun y hy ↦ (le_div_iff₀' hc).mpr (le_csSup hbdd' ⟨y, hy, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove (fun h ↦ hbdd (hbdd_iff.mp h)),
        mul_zero]

/-- Pathwise scaling identity `fbmModulus B T δ ω = T ^ (α / 2) * fbmModulus B_T (δ / T) ω`
where `B_T u ω = T ^ (-α / 2) * B (T * u) ω`. -/
theorem fbmModulus_eq_rpow_mul {Ω : Type*} (B : ℝ → Ω → ℝ) (α : ℝ) {T : ℝ} (hT : 0 < T)
    (δ : ℝ) (ω : Ω) :
    fbmModulus B T δ ω =
      T ^ (α / 2) * fbmModulus (fun u ω' ↦ T ^ (-α / 2) * B (T * u) ω') 1 (δ / T) ω := by
  let B_T : ℝ → Ω → ℝ := fun u ω' ↦ T ^ (-α / 2) * B (T * u) ω'
  have himg : ((fun p : ℝ × ℝ ↦ |B p.1 ω - B p.2 ω|) ''
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 T ∧ |p.1 - p.2| ≤ δ}) =
      (fun y : ℝ ↦ T ^ (α / 2) * y) '' ((fun q : ℝ × ℝ ↦ |B_T q.1 ω - B_T q.2 ω|) ''
        {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 1 ∧ q.2 ∈ Set.Icc 0 1 ∧ |q.1 - q.2| ≤ δ / T}) := by
    ext y; constructor
    · rintro ⟨⟨t, s⟩, ⟨ht, hs, hts⟩, rfl⟩
      refine ⟨|B_T (t / T) ω - B_T (s / T) ω|,
        ⟨⟨t / T, s / T⟩, ⟨⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩,
          ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩, ?_⟩, rfl⟩, ?_⟩
      · rw [← sub_div, abs_div, abs_of_pos hT]; exact div_le_div_of_nonneg_right hts hT.le
      · dsimp only [B_T]
        rw [mul_div_cancel₀ t hT.ne', mul_div_cancel₀ s hT.ne', ← mul_sub, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hT _), ← mul_assoc, ← Real.rpow_add hT,
          show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero, one_mul]
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩, rfl⟩
      refine ⟨⟨T * u, T * v⟩, ⟨⟨mul_nonneg hT.le hu.1, mul_le_of_le_one_right hT.le hu.2⟩,
        ⟨mul_nonneg hT.le hv.1, mul_le_of_le_one_right hT.le hv.2⟩, ?_⟩, ?_⟩
      · rw [← mul_sub, abs_mul, abs_of_pos hT]; exact (le_div_iff₀' hT).mp huv
      · dsimp only [B_T]
        rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hT _), ← mul_assoc,
          ← Real.rpow_add hT, show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rw [fbmModulus_def, himg, sSup_image_mul_of_pos (Real.rpow_pos_of_pos hT _)]
  rfl

private lemma fbmModulus_one_eq_rat_sSup {f : ℝ → ℝ} (hf : Continuous f) {h : ℝ} (hh : 0 < h) :
    sSup ((fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) ''
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ |p.1 - p.2| ≤ h}) =
    sSup ((fun q : ℚ × ℚ ↦ |f (q.1 : ℝ) - f (q.2 : ℝ)|) ''
      {q : ℚ × ℚ | (q.1 : ℝ) ∈ Set.Icc 0 1 ∧ (q.2 : ℝ) ∈ Set.Icc 0 1 ∧
        |(q.1 : ℝ) - (q.2 : ℝ)| ≤ h}) := by
  let S_real : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ |p.1 - p.2| ≤ h}
  let S_rat : Set (ℚ × ℚ) :=
    {q : ℚ × ℚ | (q.1 : ℝ) ∈ Set.Icc 0 1 ∧ (q.2 : ℝ) ∈ Set.Icc 0 1 ∧ |(q.1 : ℝ) - (q.2 : ℝ)| ≤ h}
  have hcomp : IsCompact S_real := by
    have heq : S_real = (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
        {p : ℝ × ℝ | |p.1 - p.2| ≤ h} := by
      ext p
      simp only [S_real, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc]
      tauto
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const)
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) '' S_real) :=
    hcomp.bddAbove_image ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs.continuousOn
  have hsub : ((fun q : ℚ × ℚ ↦ |f (q.1 : ℝ) - f (q.2 : ℝ)|) '' S_rat) ⊆
      ((fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) '' S_real) := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨((q.1 : ℝ), (q.2 : ℝ)), hq, rfl⟩
  have h0_mem : (0, 0) ∈ S_rat := by simp [S_rat, hh.le]
  have hne : ((fun q : ℚ × ℚ ↦ |f (q.1 : ℝ) - f (q.2 : ℝ)|) '' S_rat).Nonempty :=
    ⟨|f 0 - f 0|, ⟨(0, 0), h0_mem, by simp⟩⟩
  refine le_antisymm (csSup_le ⟨|f 0 - f 0|, ⟨(0, 0), by simp [hh.le], by simp⟩⟩ ?_)
    (csSup_le_csSup hbdd hne hsub)
  rintro _ ⟨⟨t, s⟩, ⟨ht, hs, hts⟩, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : Continuous (fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (t, s))) ε hε
  let η : ℝ := min (1 / 2) (δ₁ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ₁_pos)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let t' : ℝ := (1 - η) * t + η * (1 / 2)
  let s' : ℝ := (1 - η) * s + η * (1 / 2)
  have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (1 - η) * t := mul_nonneg (by linarith) ht.1
      dsimp [t']; linarith
    · have : (1 - η) * t ≤ (1 - η) * 1 := mul_le_mul_of_nonneg_left ht.2 (by linarith)
      dsimp [t']; linarith
  have hs'_mem : s' ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (1 - η) * s := mul_nonneg (by linarith) hs.1
      dsimp [s']; linarith
    · have : (1 - η) * s ≤ (1 - η) * 1 := mul_le_mul_of_nonneg_left hs.2 (by linarith)
      dsimp [s']; linarith
  have ht's'_dist : |t' - s'| ≤ (1 - η) * h := by
    have hdiff : t' - s' = (1 - η) * (t - s) := by dsimp [t', s']; ring
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < 1 - η)]
    exact mul_le_mul_of_nonneg_left hts (by linarith)
  have hts_t's' : max |t' - t| |s' - s| < δ₁ := by
    have ht1 : |t' - t| ≤ η := by
      have : t' - t = η * (1 / 2 - t) := by dsimp [t']; ring
      rw [this, abs_mul, abs_of_pos hη_pos]
      have : |1 / 2 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      nlinarith
    have hs1 : |s' - s| ≤ η := by
      have : s' - s = η * (1 / 2 - s) := by dsimp [s']; ring
      rw [this, abs_mul, abs_of_pos hη_pos]
      have : |1 / 2 - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      nlinarith
    have hη_lt_δ₁ : η < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
    exact max_lt (ht1.trans_lt hη_lt_δ₁) (hs1.trans_lt hη_lt_δ₁)
  let r : ℝ := min ((δ₁ - max |t' - t| |s' - s|) / 2)
    (min (min t' (1 - t')) (min (min s' (1 - s')) (η * h / 2)))
  have hr_pos : 0 < r := by
    refine lt_min (half_pos (sub_pos.mpr hts_t's'))
      (lt_min (lt_min ht'_mem.1 (sub_pos.mpr ht'_mem.2))
        (lt_min (lt_min hs'_mem.1 (sub_pos.mpr hs'_mem.2)) (half_pos (mul_pos hη_pos hh))))
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self t' hr_pos)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (sub_lt_self s' hr_pos)
  have hq₁_dist : |(q₁ : ℝ) - t'| < r := by
    rw [abs_sub_lt_iff]; constructor <;> linarith
  have hq₂_dist : |(q₂ : ℝ) - s'| < r := by
    rw [abs_sub_lt_iff]; constructor <;> linarith
  have hq_mem : (q₁, q₂) ∈ S_rat := by
    have hr_t' : r ≤ t' := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr_1t' : r ≤ 1 - t' :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hr_s' : r ≤ s' :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hr_1s' : r ≤ 1 - s' :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hr_ηh : r ≤ η * h / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨⟨by linarith [abs_sub_lt_iff.mp hq₁_dist], by linarith [abs_sub_lt_iff.mp hq₁_dist]⟩,
      ⟨by linarith [abs_sub_lt_iff.mp hq₂_dist], by linarith [abs_sub_lt_iff.mp hq₂_dist]⟩, ?_⟩
    have htri : |(q₁ : ℝ) - (q₂ : ℝ)| ≤ |(q₁ : ℝ) - t'| + |t' - s'| + |s' - (q₂ : ℝ)| := by
      have heq : (q₁ : ℝ) - (q₂ : ℝ) = ((q₁ : ℝ) - t') + (t' - s') + (s' - (q₂ : ℝ)) := by ring
      rw [heq]
      exact (abs_add_le (((q₁ : ℝ) - t') + (t' - s')) (s' - (q₂ : ℝ))).trans
        (add_le_add_left (abs_add_le ((q₁ : ℝ) - t') (t' - s')) (|s' - (q₂ : ℝ)|))
    rw [abs_sub_comm s' (q₂ : ℝ)] at htri
    linarith
  have hdist_orig : dist ((q₁ : ℝ), (q₂ : ℝ)) (t, s) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    have hr_half : r ≤ (δ₁ - max |t' - t| |s' - s|) / 2 := min_le_left _ _
    have h1 : dist (q₁ : ℝ) t < δ₁ := by
      rw [Real.dist_eq]
      have : |(q₁ : ℝ) - t| ≤ |(q₁ : ℝ) - t'| + |t' - t| := abs_sub_le _ _ _
      linarith [le_max_left |t' - t| |s' - s|]
    have h2 : dist (q₂ : ℝ) s < δ₁ := by
      rw [Real.dist_eq]
      have : |(q₂ : ℝ) - s| ≤ |(q₂ : ℝ) - s'| + |s' - s| := abs_sub_le _ _ _
      linarith [le_max_right |t' - t| |s' - s|]
    exact ⟨h1, h2⟩
  have hval_close : |(|f (q₁ : ℝ) - f (q₂ : ℝ)| - |f t - f s|)| < ε := by
    simpa [Real.dist_eq] using hδ₁ hdist_orig
  have hle_sup : |f (q₁ : ℝ) - f (q₂ : ℝ)| ≤
      sSup ((fun q : ℚ × ℚ ↦ |f (q.1 : ℝ) - f (q.2 : ℝ)|) '' S_rat) :=
    le_csSup (hbdd.mono hsub) ⟨(q₁, q₂), hq_mem, rfl⟩
  linarith [(abs_sub_lt_iff.mp hval_close).2]

/-- `fbmModulus B T δ` is `P`-a.e. measurable for any `P`-a.e. continuous `B` and `T, δ > 0`. -/
theorem aemeasurable_fbmModulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : ∀ t, AEMeasurable (B t) P)
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    AEMeasurable (fbmModulus B T δ) P := by
  let B_T : ℝ → Ω → ℝ := fun u ω ↦ T ^ (-(1 : ℝ) / 2) * B (T * u) ω
  have hB_T : ∀ u, AEMeasurable (B_T u) P := fun u ↦ (hB (T * u)).const_mul _
  have hcont_T : ∀ᵐ ω ∂P, Continuous (B_T · ω) :=
    hcont.mono fun ω hω ↦ continuous_const.mul (hω.comp (continuous_const.mul continuous_id))
  let S_rat := {q : ℚ × ℚ | (q.1 : ℝ) ∈ Set.Icc 0 1 ∧ (q.2 : ℝ) ∈ Set.Icc 0 1 ∧
    |(q.1 : ℝ) - (q.2 : ℝ)| ≤ δ / T}
  have hS_cnt : S_rat.Countable := Set.to_countable S_rat
  have hrat_meas : AEMeasurable (fun ω ↦
      sSup ((fun q : ℚ × ℚ ↦ |B_T (q.1 : ℝ) ω - B_T (q.2 : ℝ) ω|) '' S_rat)) P := by
    have heq : (fun ω ↦ sSup ((fun q : ℚ × ℚ ↦ |B_T (q.1 : ℝ) ω - B_T (q.2 : ℝ) ω|) '' S_rat)) =
        fun ω ↦ ⨆ q : S_rat, |B_T (q.1.1 : ℝ) ω - B_T (q.1.2 : ℝ) ω| := by
      ext ω; rw [image_eq_range]; rfl
    rw [heq]; have : Countable S_rat := hS_cnt.to_subtype
    exact AEMeasurable.iSup fun q ↦ ((hB_T _).sub (hB_T _)).norm
  have hae_eq : (fun ω ↦ T ^ ((1 : ℝ) / 2) *
      sSup ((fun q : ℚ × ℚ ↦ |B_T (q.1 : ℝ) ω - B_T (q.2 : ℝ) ω|) '' S_rat)) =ᵐ[P]
      fbmModulus B T δ := by
    filter_upwards [hcont_T] with ω hω
    rw [fbmModulus_eq_rpow_mul B 1 hT δ ω, fbmModulus_def,
      fbmModulus_one_eq_rat_sSup hω (div_pos hδ hT)]
  exact (hrat_meas.const_mul _).congr hae_eq

private lemma measureReal_mono_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t := by
  have h' : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t := h
  have hnull : P (s \ t) = 0 := by
    rw [ae_iff] at h'
    exact measure_mono_null
      (fun ω (hω : ω ∈ s \ t) ↦ show ¬ (ω ∈ s → ω ∈ t) from fun himp ↦ hω.2 (himp hω.1)) h'
  calc P.real s ≤ P.real (t ∪ (s \ t)) :=
        measureReal_mono (fun ω hω ↦ by by_cases ht : ω ∈ t <;> simp [hω, ht]) (measure_ne_top P _)
    _ ≤ P.real t + P.real (s \ t) := measureReal_union_le _ _
    _ = P.real t := by simp [Measure.real, hnull]

private lemma fbmModulus_one_le_two_mul_sup_blocks {f : ℝ → ℝ} (hf : Continuous f) {h : ℝ}
    (hh : 0 < h) (N : ℕ) (hN : 1 ≤ N) (hNh : (N : ℝ) * h ≤ 1) :
    sSup ((fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) ''
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ |p.1 - p.2| ≤ h}) ≤
    2 * ((Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun k : ℕ ↦ ⨆ w : Set.Icc (0 : ℝ) 1,
        |f (min 1 (((k : ℝ) + 2 * (w : ℝ)) / (N : ℝ))) - f ((k : ℝ) / (N : ℝ))|)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine csSup_le ⟨|f 0 - f 0|, ⟨(0, 0), by simp [hh.le], by simp⟩⟩ ?_
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
  let a : ℝ := min u v
  let b : ℝ := max u v
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hu.1 hv.1, (min_le_left u v).trans hu.2⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨(le_max_left u v).trans' hu.1, max_le hu.2 hv.2⟩
  have hab_le : a ≤ b := min_le_max
  have hba_dist : b - a ≤ h := by
    have habs : b - a = |u - v| := by
      rcases le_total u v with hle | hle
      · simp [a, b, min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      · simp [a, b, min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact habs ▸ huv
  let k : ℕ := min (Nat.floor ((N : ℝ) * a)) (N - 1)
  have hk_mem : k ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_of_le_pred (by omega) (min_le_right _ _))
  have hk_le_Na : (k : ℝ) ≤ (N : ℝ) * a := by
    rcases le_or_gt (Nat.floor ((N : ℝ) * a)) (N - 1) with hle | hgt
    · simpa [k, min_eq_left hle] using Nat.floor_le (mul_nonneg hN_pos.le ha_mem.1)
    · have hk_eq : (k : ℝ) = (N : ℝ) - 1 := by
        simp only [k, min_eq_right hgt.le, Nat.cast_sub hN, Nat.cast_one]
      have hgt' : (N : ℝ) - 1 < (Nat.floor ((N : ℝ) * a) : ℝ) := by
        have h1 : N ≤ Nat.floor ((N : ℝ) * a) := by omega
        have h2 : (N : ℝ) ≤ (Nat.floor ((N : ℝ) * a) : ℝ) := by exact_mod_cast h1
        linarith
      linarith [Nat.floor_le (mul_nonneg hN_pos.le ha_mem.1)]
  have hNb_le_k2 : (N : ℝ) * b ≤ (k : ℝ) + 2 := by
    rcases le_or_gt (Nat.floor ((N : ℝ) * a)) (N - 1) with hle | hgt
    · have ha1 : (N : ℝ) * a ≤ (k : ℝ) + 1 := by
        simp only [k, min_eq_left hle]; exact (Nat.lt_floor_add_one ((N : ℝ) * a)).le
      have hNb_Na : (N : ℝ) * b ≤ (N : ℝ) * a + 1 := by
        have hmul := mul_le_mul_of_nonneg_left hba_dist hN_pos.le
        rw [mul_sub] at hmul; linarith
      linarith
    · have hk_eq : (k : ℝ) = (N : ℝ) - 1 := by
        simp only [k, min_eq_right hgt.le, Nat.cast_sub hN, Nat.cast_one]
      nlinarith [hb_mem.2]
  let wa : Set.Icc (0 : ℝ) 1 := ⟨((N : ℝ) * a - (k : ℝ)) / 2,
    div_nonneg (sub_nonneg.mpr hk_le_Na) zero_le_two,
    (div_le_one zero_lt_two).mpr (by linarith [mul_le_mul_of_nonneg_left hab_le hN_pos.le])⟩
  let wb : Set.Icc (0 : ℝ) 1 := ⟨((N : ℝ) * b - (k : ℝ)) / 2,
    div_nonneg (sub_nonneg.mpr (hk_le_Na.trans (mul_le_mul_of_nonneg_left hab_le hN_pos.le)))
      zero_le_two,
    (div_le_one zero_lt_two).mpr (by linarith)⟩
  have ha_repr : min 1 (((k : ℝ) + 2 * (wa : ℝ)) / (N : ℝ)) = a := by
    have hval : ((k : ℝ) + 2 * (wa : ℝ)) / (N : ℝ) = a := by
      dsimp [wa]; field_simp [hN_pos.ne']; ring
    rw [hval, min_eq_right ha_mem.2]
  have hb_repr : min 1 (((k : ℝ) + 2 * (wb : ℝ)) / (N : ℝ)) = b := by
    have hval : ((k : ℝ) + 2 * (wb : ℝ)) / (N : ℝ) = b := by
      dsimp [wb]; field_simp [hN_pos.ne']; ring
    rw [hval, min_eq_right hb_mem.2]
  have hbdd_k : BddAbove (Set.range fun w : Set.Icc (0 : ℝ) 1 ↦
      |f (min 1 (((k : ℝ) + 2 * (w : ℝ)) / (N : ℝ))) - f ((k : ℝ) / (N : ℝ))|) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      ((hf.comp (continuous_const.min ((continuous_const.add
        (continuous_const.mul continuous_id)).div_const _))).sub continuous_const).abs.continuousOn
    exact ⟨M, by rintro _ ⟨w, rfl⟩; exact hM ⟨w.1, w.2, rfl⟩⟩
  have hfa_le : |f a - f ((k : ℝ) / (N : ℝ))| ≤ ⨆ w : Set.Icc (0 : ℝ) 1,
      |f (min 1 (((k : ℝ) + 2 * (w : ℝ)) / (N : ℝ))) - f ((k : ℝ) / (N : ℝ))| := by
    rw [← ha_repr]; exact le_ciSup hbdd_k wa
  have hfb_le : |f b - f ((k : ℝ) / (N : ℝ))| ≤ ⨆ w : Set.Icc (0 : ℝ) 1,
      |f (min 1 (((k : ℝ) + 2 * (w : ℝ)) / (N : ℝ))) - f ((k : ℝ) / (N : ℝ))| := by
    rw [← hb_repr]; exact le_ciSup hbdd_k wb
  have huv_eq : |f u - f v| = |f b - f a| := by
    rcases le_total u v with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle, abs_sub_comm]
    · simp [a, b, min_eq_right hle, max_eq_left hle]
  have htri : |f b - f a| ≤ |f b - f ((k : ℝ) / (N : ℝ))| + |f a - f ((k : ℝ) / (N : ℝ))| := by
    have heq : f b - f a = (f b - f ((k : ℝ) / (N : ℝ))) - (f a - f ((k : ℝ) / (N : ℝ))) := by ring
    rw [heq]; exact (abs_sub _ _).trans_eq (by ring)
  have hblock : |f b - f a| ≤ 2 * (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j : ℕ ↦ ⨆ w : Set.Icc (0 : ℝ) 1,
        |f (min 1 (((j : ℝ) + 2 * (w : ℝ)) / (N : ℝ))) - f ((j : ℝ) / (N : ℝ))|) := by
    have hsup := Finset.le_sup' (f := fun j : ℕ ↦ ⨆ w : Set.Icc (0 : ℝ) 1,
      |f (min 1 (((j : ℝ) + 2 * (w : ℝ)) / (N : ℝ))) - f ((j : ℝ) / (N : ℝ))|) hk_mem
    linarith [htri, hfa_le, hfb_le]
  change |f u - f v| ≤ _
  linarith [huv_eq, hblock]

private lemma union_sup'_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 2 ≤ N) {W : ℕ → Ω → ℝ} {A : ℝ}
    (htail : ∀ k ∈ Finset.range N, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | A * (1 + u) ≤ W k ω} ≤ 4 * Real.exp (-u ^ 2 / 2)) :
    ∀ y : ℝ, 0 ≤ y →
      P.real {ω | A * (1 + √(2 * Real.log N) + y) ≤
        (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦ W k ω)} ≤
      4 * Real.exp (-y ^ 2 / 2) := fun y hy ↦ by
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  let x : ℝ := √(2 * Real.log N) + y
  have hx_nn : 0 ≤ x := add_nonneg (Real.sqrt_nonneg _) hy
  have hsub : {ω | A * (1 + √(2 * Real.log N) + y) ≤
      (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦ W k ω)} ⊆
      ⋃ k ∈ Finset.range N, {ω | A * (1 + x) ≤ W k ω} := fun ω hω ↦ by
    obtain ⟨k, hk, hWk⟩ := (Finset.le_sup'_iff _).mp (by
      simpa only [Set.mem_ofPred_eq, show 1 + √(2 * Real.log N) + y = 1 + x by dsimp [x]; ring]
        using hω)
    exact Set.mem_biUnion hk hWk
  calc P.real {ω | A * (1 + √(2 * Real.log N) + y) ≤
        (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦ W k ω)}
      ≤ P.real (⋃ k ∈ Finset.range N, {ω | A * (1 + x) ≤ W k ω}) :=
          measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ k ∈ Finset.range N, P.real {ω | A * (1 + x) ≤ W k ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, 4 * Real.exp (-x ^ 2 / 2) :=
        Finset.sum_le_sum fun k hk ↦ htail k hk x hx_nn
    _ = (N : ℝ) * (4 * Real.exp (-x ^ 2 / 2)) := by simp
    _ ≤ 4 * Real.exp (-y ^ 2 / 2) := by
        have hsq : 2 * Real.log N + y ^ 2 ≤ x ^ 2 := by
          dsimp [x]; nlinarith [Real.sq_sqrt (mul_nonneg zero_le_two hlogN_nn),
            Real.sqrt_nonneg (2 * Real.log N)]
        have hexp_le : Real.exp (-x ^ 2 / 2) ≤ (N : ℝ)⁻¹ * Real.exp (-y ^ 2 / 2) := by
          rw [← Real.exp_log (inv_pos.mpr (by linarith : (0 : ℝ) < N)),
            Real.log_inv, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        calc (N : ℝ) * (4 * Real.exp (-x ^ 2 / 2))
            = 4 * ((N : ℝ) * Real.exp (-x ^ 2 / 2)) := by ring
          _ ≤ 4 * ((N : ℝ) * ((N : ℝ)⁻¹ * Real.exp (-y ^ 2 / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                (by norm_num)
          _ = 4 * Real.exp (-y ^ 2 / 2) := by
              field_simp [show (N : ℝ) ≠ 0 by positivity]

private lemma rpow_integral_le_of_shifted_subgaussian_tail_ge_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_nn : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (hZ_meas : AEMeasurable Z P) {B₀ : ℝ} (hB₀ : 1 ≤ B₀) {A : ℝ} (hA : 0 < A)
    (htail : ∀ y : ℝ, 0 ≤ y → P.real {ω | A * (B₀ + y) ≤ Z ω} ≤ 4 * Real.exp (-y ^ 2 / 2))
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ (Z ω) ^ p) P ∧
      (∫ ω, (Z ω) ^ p ∂P) ^ (1 / p) ≤
        A * B₀ * (1 + 4 * p * ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) ^
          (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1_nn : 0 ≤ p - 1 := sub_nonneg.mpr hp
  let k : ℕ := ⌈p - 1⌉₊
  have hint_poly : Integrable (fun y : ℝ ↦ y ^ (k : ℝ) * Real.exp (-y ^ 2 / 2)) volume := by
    have h0 := integrable_rpow_mul_exp_neg_mul_sq (half_pos zero_lt_one)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))
    refine h0.congr (.of_forall fun y ↦ ?_)
    dsimp only; ring_nf
  have hint_g0 : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) volume := by
    simpa [div_eq_mul_inv, mul_comm] using integrable_exp_neg_mul_sq (half_pos zero_lt_one)
  have hint_dom_vol : Integrable (fun y : ℝ ↦
      (2 ^ k) * (Real.exp (-y ^ 2 / 2) + y ^ (k : ℝ) * Real.exp (-y ^ 2 / 2))) volume :=
    (hint_g0.add hint_poly).const_mul (2 ^ k)
  have hint_tail : IntegrableOn (fun y : ℝ ↦ (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2))
      (Set.Ioi 0) := by
    have hmeas : Measurable (fun y : ℝ ↦ (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) := by fun_prop
    refine hint_dom_vol.integrableOn.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have h1y : 1 ≤ 1 + y := by linarith
    have hp1 : (1 + y) ^ (p - 1) ≤ (1 + y) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1y (Nat.le_ceil _)
    have hbin : (1 + y) ^ (k : ℝ) ≤ (2 ^ k) * (1 + y ^ (k : ℝ)) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      rcases le_total y 1 with hy1 | hy1
      · have : (1 + y) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) _
        nlinarith [pow_nonneg hy.le k, pow_pos (two_pos : (0 : ℝ) < 2) k]
      · have : (1 + y) ^ k ≤ (2 * y) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) _
        rw [mul_pow] at this
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    calc (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)
        ≤ ((2 ^ k) * (1 + y ^ (k : ℝ))) * Real.exp (-y ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hp1.trans hbin) (Real.exp_pos _).le
      _ = (2 ^ k) * (Real.exp (-y ^ 2 / 2) + y ^ (k : ℝ) * Real.exp (-y ^ 2 / 2)) := by ring
  let M : ℝ := A * B₀
  have hM_pos : 0 < M := mul_pos hA (zero_lt_one.trans_le hB₀)
  have hZ_rpow_meas : AEMeasurable (fun ω ↦ (Z ω) ^ p) P :=
    (Real.continuous_rpow_const hp_pos.le).measurable.comp_aemeasurable hZ_meas
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ p) ∂P =
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1)) := by
    refine (lintegral_congr_ae ?_).trans (lintegral_comp_eq_lintegral_meas_lt_mul P hZ_nn hZ_meas
      (fun t _ ↦ (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < p - 1)).const_mul p)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun (t : ℝ) (ht : 0 < t) ↦
        mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _)))
    filter_upwards [hZ_nn] with ω _
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)),
      Real.zero_rpow (by linarith : p - 1 + 1 ≠ 0), sub_zero,
      show p - 1 + 1 = p by ring, mul_div_cancel₀ _ hp_pos.ne']
  have hsplit : (∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1))) =
      (∫⁻ t in Set.Ioc 0 M, P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1))) +
        ∫⁻ t in Set.Ioi M, P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1)) := by
    rw [← lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      Ioc_union_Ioi_eq_Ioi hM_pos.le]
  have hpart1 : (∫⁻ t in Set.Ioc 0 M, P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1))) ≤
      ENNReal.ofReal (M ^ p) := by
    calc (∫⁻ t in Set.Ioc 0 M, P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1)))
        ≤ ∫⁻ t in Set.Ioc 0 M, 1 * ENNReal.ofReal (p * t ^ (p - 1)) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
            mul_le_mul_of_nonneg_right prob_le_one zero_le
      _ = ENNReal.ofReal (∫ t in Set.Ioc 0 M, p * t ^ (p - 1)) := by
          simp_rw [one_mul]
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegral.intervalIntegrable_rpow'
              (by linarith : (-1 : ℝ) < p - 1)).1.const_mul p)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
              mul_nonneg hp_pos.le (Real.rpow_nonneg ht.1.le _))]
      _ = ENNReal.ofReal (M ^ p) := by
          rw [← intervalIntegral.integral_of_le hM_pos.le, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)),
            Real.zero_rpow (by linarith : p - 1 + 1 ≠ 0), sub_zero,
            show p - 1 + 1 = p by ring, mul_div_cancel₀ _ hp_pos.ne']
  have hpart2 : (∫⁻ t in Set.Ioi M, P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1))) ≤
      ENNReal.ofReal (M ^ p * (4 * p *
        ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2))) := by
    have hdom2 : ∀ t ∈ Set.Ioi M,
        P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1)) ≤
          ENNReal.ofReal (4 * p * t ^ (p - 1) * Real.exp (-((t - M) / A) ^ 2 / 2)) := fun t ht ↦ by
      have ht_pos : 0 < t := hM_pos.trans ht
      have hy_nn : 0 ≤ (t - M) / A := div_nonneg (sub_nonneg.mpr ht.le) hA.le
      have heq_t : A * (B₀ + (t - M) / A) = t := by dsimp [M]; field_simp [hA.ne']; ring
      have hsub_t : {ω | t < Z ω} ⊆ {ω | A * (B₀ + (t - M) / A) ≤ Z ω} := fun ω hω ↦ by
        change A * (B₀ + (t - M) / A) ≤ Z ω
        rw [heq_t]
        exact le_of_lt hω
      have hmeas_le : P.real {ω | t < Z ω} ≤ 4 * Real.exp (-((t - M) / A) ^ 2 / 2) :=
        (measureReal_mono hsub_t (measure_ne_top P _)).trans (htail ((t - M) / A) hy_nn)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | t < Z ω}),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : P.real {ω | t < Z ω} * (p * t ^ (p - 1)) ≤
          4 * Real.exp (-((t - M) / A) ^ 2 / 2) * (p * t ^ (p - 1)) :=
        mul_le_mul_of_nonneg_right hmeas_le (by positivity)
      exact h1.trans_eq (by ring)
    have hint_g : IntegrableOn (fun y : ℝ ↦
        4 * p * M ^ p * ((1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2))) (Set.Ioi 0) :=
      hint_tail.const_mul _
    have hint_lhs_y : IntegrableOn (fun y : ℝ ↦
        |A| • (4 * p * (M + A * y) ^ (p - 1) * Real.exp (-((M + A * y - M) / A) ^ 2 / 2)))
        (Set.Ioi 0) := by
      refine hint_g.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      rw [abs_of_pos hA, smul_eq_mul, Real.norm_of_nonneg (by positivity),
        show (M + A * y - M) / A = y by field_simp [hA.ne']; ring]
      have hMA : M + A * y ≤ M * (1 + y) := by dsimp [M]; nlinarith [mul_nonneg hA.le hy.le]
      have hp_le := Real.rpow_le_rpow (by positivity) hMA hp1_nn
      rw [Real.mul_rpow hM_pos.le (by linarith)] at hp_le
      have hA_le_M : A ≤ M := le_mul_of_one_le_right hA.le hB₀
      have hsub_le : (M + A * y) ^ (p - 1) * A ≤ M ^ p * (1 + y) ^ (p - 1) := by
        calc (M + A * y) ^ (p - 1) * A
            ≤ (M ^ (p - 1) * (1 + y) ^ (p - 1)) * M :=
              mul_le_mul hp_le hA_le_M hA.le (by positivity)
          _ = (M ^ (p - 1) * M) * (1 + y) ^ (p - 1) := by ring
          _ = M ^ p * (1 + y) ^ (p - 1) := by
              rw [← Real.rpow_add_one hM_pos.ne', sub_add_cancel]
      have hmul_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub_le
        (Real.exp_pos (-y ^ 2 / 2)).le) (by positivity : 0 ≤ 4 * p)
      calc A * (4 * p * (M + A * y) ^ (p - 1) * Real.exp (-y ^ 2 / 2))
          = 4 * p * ((M + A * y) ^ (p - 1) * A * Real.exp (-y ^ 2 / 2)) := by ring
        _ ≤ 4 * p * (M ^ p * (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) := hmul_le
        _ = 4 * p * M ^ p * ((1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) := by ring
    have hint_rhs : IntegrableOn (fun t : ℝ ↦
        4 * p * t ^ (p - 1) * Real.exp (-((t - M) / A) ^ 2 / 2)) (Set.Ioi M) := by
      have hmap_int := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
        (fun y _ ↦ (((hasDerivAt_id y).const_mul A).const_add M).congr_deriv
          (mul_one A) |>.hasDerivWithinAt)
        (fun x _ y _ hxy ↦ mul_left_cancel₀ hA.ne' (add_left_cancel hxy))
        (f := fun y : ℝ ↦ M + A * y) (f' := fun _ ↦ A)
        (g := fun t : ℝ ↦ 4 * p * t ^ (p - 1) * Real.exp (-((t - M) / A) ^ 2 / 2))).mpr hint_lhs_y
      have himg_eq : (fun y : ℝ ↦ M + A * y) '' Set.Ioi 0 = Set.Ioi M := by
        ext t; constructor
        · rintro ⟨y, hy : 0 < y, rfl⟩; exact lt_add_of_pos_right M (mul_pos hA hy)
        · intro ht; refine ⟨(t - M) / A, div_pos (sub_pos.mpr ht) hA, ?_⟩
          field_simp [hA.ne']; ring
      rwa [himg_eq] at hmap_int
    have hchg : (∫ t in Set.Ioi M, 4 * p * t ^ (p - 1) * Real.exp (-((t - M) / A) ^ 2 / 2)) ≤
        ∫ y in Set.Ioi (0 : ℝ), 4 * p * M ^ p *
          ((1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) := by
      have hmap := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Set.Ioi (0 : ℝ)) (f := fun y : ℝ ↦ M + A * y) (f' := fun _ ↦ A) measurableSet_Ioi
        (fun y _ ↦ (((hasDerivAt_id y).const_mul A).const_add M).congr_deriv
          (mul_one A) |>.hasDerivWithinAt)
        (fun x _ y _ hxy ↦ mul_left_cancel₀ hA.ne' (add_left_cancel hxy))
        (fun t : ℝ ↦ 4 * p * t ^ (p - 1) * Real.exp (-((t - M) / A) ^ 2 / 2))
      have himg_eq : (fun y : ℝ ↦ M + A * y) '' Set.Ioi 0 = Set.Ioi M := by
        ext t; constructor
        · rintro ⟨y, hy : 0 < y, rfl⟩; exact lt_add_of_pos_right M (mul_pos hA hy)
        · intro ht; refine ⟨(t - M) / A, div_pos (sub_pos.mpr ht) hA, ?_⟩
          field_simp [hA.ne']; ring
      rw [himg_eq] at hmap; rw [hmap]
      refine setIntegral_mono_on hint_lhs_y hint_g measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [abs_of_pos hA, smul_eq_mul, show (M + A * y - M) / A = y by field_simp [hA.ne']; ring]
      have hsub_le : (M + A * y) ^ (p - 1) * A ≤ M ^ p * (1 + y) ^ (p - 1) := by
        have hMA : M + A * y ≤ M * (1 + y) := by dsimp [M]; nlinarith [mul_nonneg hA.le hy.le]
        have hp_le := Real.rpow_le_rpow (by positivity) hMA hp1_nn
        rw [Real.mul_rpow hM_pos.le (by linarith)] at hp_le
        have hA_le_M : A ≤ M := le_mul_of_one_le_right hA.le hB₀
        calc (M + A * y) ^ (p - 1) * A
            ≤ (M ^ (p - 1) * (1 + y) ^ (p - 1)) * M :=
              mul_le_mul hp_le hA_le_M hA.le (by positivity)
          _ = (M ^ (p - 1) * M) * (1 + y) ^ (p - 1) := by ring
          _ = M ^ p * (1 + y) ^ (p - 1) := by
              rw [← Real.rpow_add_one hM_pos.ne', sub_add_cancel]
      have hmul_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub_le
        (Real.exp_pos (-y ^ 2 / 2)).le) (by positivity : 0 ≤ 4 * p)
      calc A * (4 * p * (M + A * y) ^ (p - 1) * Real.exp (-y ^ 2 / 2))
          = 4 * p * ((M + A * y) ^ (p - 1) * A * Real.exp (-y ^ 2 / 2)) := by ring
        _ ≤ 4 * p * (M ^ p * (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) := hmul_le
        _ = 4 * p * M ^ p * ((1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) := by ring
    calc (∫⁻ t in Set.Ioi M, P {ω | t < Z ω} * ENNReal.ofReal (p * t ^ (p - 1)))
        ≤ ∫⁻ t in Set.Ioi M,
            ENNReal.ofReal (4 * p * t ^ (p - 1) * Real.exp (-((t - M) / A) ^ 2 / 2)) :=
          setLIntegral_mono' measurableSet_Ioi hdom2
      _ = ENNReal.ofReal
            (∫ t in Set.Ioi M, 4 * p * t ^ (p - 1) * Real.exp (-((t - M) / A) ^ 2 / 2)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_rhs
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : M < t) ↦
              mul_nonneg (mul_nonneg (by positivity)
                (Real.rpow_nonneg (hM_pos.trans ht).le _)) (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal (M ^ p * (4 * p *
            ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          refine hchg.trans_eq ?_
          rw [integral_const_mul]
          ring
  have hJ_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2) :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun (y : ℝ) (hy : 0 < y) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ p) ∂P ≤
      ENNReal.ofReal (M ^ p * (1 + 4 * p *
        ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2))) := by
    rw [hlint_eq, hsplit]
    refine (add_le_add hpart1 hpart2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; ring_nf; rfl
  have hint_Zp : Integrable (fun ω ↦ (Z ω) ^ p) P := by
    refine ⟨hZ_rpow_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun ω ↦ ‖(Z ω) ^ p‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal ((Z ω) ^ p) :=
      hZ_nn.mono fun ω hω ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg hω p)
    rw [HasFiniteIntegral, lintegral_congr_ae henorm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_Zp, ?_⟩
  have hint_eq_lint : ∫ ω, (Z ω) ^ p ∂P = (∫⁻ ω, ENNReal.ofReal ((Z ω) ^ p) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (hZ_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)
      hint_Zp.aestronglyMeasurable
  have hint_ub : ∫ ω, (Z ω) ^ p ∂P ≤
      M ^ p * (1 + 4 * p * ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) := by
    rw [hint_eq_lint]
    exact ((ENNReal.toReal_le_toReal (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hlint_le).trans_eq (ENNReal.toReal_ofReal (by positivity))
  calc (∫ ω, (Z ω) ^ p ∂P) ^ (1 / p)
      ≤ (M ^ p * (1 + 4 * p *
          ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2))) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg_of_ae (hZ_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p))
          hint_ub (one_div_nonneg.mpr hp_pos.le)
    _ = (M ^ p) ^ (1 / p) * (1 + 4 * p *
          ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = M * (1 + 4 * p *
          ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (p - 1) * Real.exp (-y ^ 2 / 2)) ^ (1 / p) := by
        rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Uniform modulus-of-continuity `L^p` moment bound (Lemma 3.2, `T`-uniform form)**: for any
`p > 0` and `α ∈ (0, 2)`, there exists a constant `C > 0` (independent of `T, B, P, δ`) such that
for any `T > 0`, any two-sided fractional Brownian motion `B` with index `α` under `P`, and every
`0 < δ < T / 4`,
`(∫ ω, (fbmModulus B T δ ω) ^ p ∂P) ^ (1 / p) ≤ C * δ ^ (α / 2) * √(|Real.log (δ / T)|)`. -/
theorem exists_const_rpow_integral_fbmModulus_le_of_lt_quarter {p α : ℝ} (hp : 0 < p)
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C > 0,
      ∀ {T : ℝ}, 0 < T →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
          IsTwoSidedFBM (α / 2) B P →
          ∀ {δ : ℝ}, 0 < δ → δ < T / 4 →
            Integrable (fun ω ↦ (fbmModulus B T δ ω) ^ p) P ∧
            (∫ ω, (fbmModulus B T δ ω) ^ p ∂P) ^ (1 / p) ≤
              C * δ ^ (α / 2) * √(|Real.log (δ / T)|) := by
  obtain ⟨K_sup, hK_pos, _, _, hdudley⟩ := exists_fbm_unit_sup_bounds hα0 hα2.le
  let r : ℝ := max p 1
  have hr1 : 1 ≤ r := le_max_right p 1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hJr_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (r - 1) * Real.exp (-y ^ 2 / 2) :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun (y : ℝ) (hy : 0 < y) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
  let I_r : ℝ := (1 + 4 * r *
    ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ (r - 1) * Real.exp (-y ^ 2 / 2)) ^ (1 / r)
  have hIr_pos : 0 < I_r := Real.rpow_pos_of_pos (by positivity) _
  let C_tot : ℝ := 2 * (4 ^ (α / 2) * K_sup) * 4 * I_r
  refine ⟨C_tot, by positivity, ?_⟩
  intro T hT Ω _ P B hB δ hδ0 hδ_lt
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let h : ℝ := δ / T
  have hh0 : 0 < h := div_pos hδ0 hT
  have hh_lt : h < 1 / 4 := by dsimp [h]; rw [div_lt_iff₀ hT]; linarith
  have hinv_gt4 : (4 : ℝ) < h⁻¹ := by
    rw [show (4 : ℝ) = ((1 / 4 : ℝ))⁻¹ by norm_num]
    exact inv_strictAnti₀ hh0 hh_lt
  let N : ℕ := Nat.floor (h⁻¹)
  have hN_ge4 : 4 ≤ N := Nat.le_floor hinv_gt4.le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNh : (N : ℝ) * h ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hh0.le)) hh0.le).trans_eq
      (inv_mul_cancel₀ hh0.ne')
  have hN_le : (N : ℝ) ≤ h⁻¹ := Nat.floor_le (inv_nonneg.mpr hh0.le)
  have h2N_le : 2 / (N : ℝ) ≤ 4 * h := by
    have hlt_N1 : h⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one (h⁻¹)
    have h4N : (4 : ℝ) ≤ N := by exact_mod_cast hN_ge4
    have hinv_lt_2N : h⁻¹ ≤ 2 * (N : ℝ) := by linarith
    have h1 : 1 ≤ 2 * (N : ℝ) * h := by
      have := mul_le_mul_of_nonneg_right hinv_lt_2N hh0.le
      rwa [inv_mul_cancel₀ hh0.ne'] at this
    rw [div_le_iff₀ hN_pos]
    linarith [show 4 * h * (N : ℝ) = 2 * (2 * (N : ℝ) * h) by ring]
  let B_T : ℝ → Ω → ℝ := fun u ω ↦ T ^ (-α / 2) * B (T * u) ω
  have hBT : IsTwoSidedFBM (α / 2) B_T P := by
    simpa only [B_T, neg_div] using hB.isTwoSidedFBM_scale hT
  let W : ℕ → Ω → ℝ := fun k ω ↦ ⨆ w : Set.Icc (0 : ℝ) 1,
    |B_T (min 1 (((k : ℝ) + 2 * (w : ℝ)) / (N : ℝ))) ω - B_T ((k : ℝ) / (N : ℝ)) ω|
  let A : ℝ := (2 / (N : ℝ)) ^ (α / 2) * K_sup
  have hA_pos : 0 < A := by positivity
  have hW_tail : ∀ k ∈ Finset.range N, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | A * (1 + u) ≤ W k ω} ≤ 4 * Real.exp (-u ^ 2 / 2) := by
    intro k hk u hu
    have hk_lt : k < N := Finset.mem_range.mp hk
    let B_k : ℝ → Ω → ℝ := fun v ω ↦
      (2 / (N : ℝ)) ^ (-α / 2) * (B_T ((2 / (N : ℝ)) * v + (k : ℝ) / (N : ℝ)) ω -
        B_T ((k : ℝ) / (N : ℝ)) ω)
    have hBk : IsTwoSidedFBM (α / 2) B_k P := by
      simpa only [B_k, neg_div] using
        (hBT.shift_sub (half_pos hα0) ((k : ℝ) / (N : ℝ))).isTwoSidedFBM_scale
          (show 0 < 2 / (N : ℝ) by positivity)
    have hae_sub : {ω | A * (1 + u) ≤ W k ω} ≤ᵐ[P]
        {ω | K_sup * (1 + u) ≤ ⨆ v : Set.Icc (0 : ℝ) 1, |B_k (v : ℝ) ω|} := by
      filter_upwards [hBk.ae_continuous] with ω hcont_k hWk
      have hWk_le : W k ω ≤ (2 / (N : ℝ)) ^ (α / 2) * ⨆ v : Set.Icc (0 : ℝ) 1, |B_k (v : ℝ) ω| := by
        refine ciSup_le fun w ↦ ?_
        let v_val : ℝ := min (((N : ℝ) - (k : ℝ)) / 2) (w : ℝ)
        have hv_mem : v_val ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_min (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk_lt.le)) zero_le_two) w.2.1,
           (min_le_right _ _).trans w.2.2⟩
        have hmin_eq : min 1 (((k : ℝ) + 2 * (w : ℝ)) / (N : ℝ)) =
            (2 / (N : ℝ)) * v_val + (k : ℝ) / (N : ℝ) := by
          dsimp [v_val]
          rcases le_total (((N : ℝ) - (k : ℝ)) / 2) (w : ℝ) with hle | hle
          · rw [min_eq_left hle, min_eq_left (by rw [le_div_iff₀ hN_pos]; linarith)]
            field_simp [hN_pos.ne']; ring
          · rw [min_eq_right hle, min_eq_right (by rw [div_le_iff₀ hN_pos]; linarith)]
            field_simp [hN_pos.ne']; ring
        have hterm_eq : |B_T (min 1 (((k : ℝ) + 2 * (w : ℝ)) / (N : ℝ))) ω -
            B_T ((k : ℝ) / (N : ℝ)) ω| = (2 / (N : ℝ)) ^ (α / 2) * |B_k v_val ω| := by
          rw [hmin_eq]; dsimp [B_k]
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), ← mul_assoc,
            ← Real.rpow_add (by positivity), show α / 2 + -α / 2 = 0 by ring,
            Real.rpow_zero, one_mul]
        rw [hterm_eq]
        refine mul_le_mul_of_nonneg_left
          (le_ciSup (f := fun v : Set.Icc (0 : ℝ) 1 ↦ |B_k (v : ℝ) ω|) ?_
            (⟨v_val, hv_mem⟩ : Set.Icc (0 : ℝ) 1))
          (Real.rpow_nonneg (by positivity) _)
        obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont_k.abs.continuousOn
        exact ⟨M, by rintro _ ⟨v, rfl⟩; exact hM ⟨v.1, v.2, rfl⟩⟩
      change A * (1 + u) ≤ W k ω at hWk
      have hmul : (2 / (N : ℝ)) ^ (α / 2) * (K_sup * (1 + u)) ≤
          (2 / (N : ℝ)) ^ (α / 2) * ⨆ v : Set.Icc (0 : ℝ) 1, |B_k (v : ℝ) ω| :=
        (by dsimp [A] at hWk; linarith : (2 / (N : ℝ)) ^ (α / 2) * (K_sup * (1 + u)) ≤ W k ω).trans
          hWk_le
      exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos (by positivity) _)
    exact (measureReal_mono_of_ae hae_sub).trans ((hdudley hBk).1 u hu)
  let Z₁ : Ω → ℝ := fbmModulus B_T 1 h
  have hZ₁_nn : ∀ᵐ ω ∂P, 0 ≤ Z₁ ω := ae_of_all _ fun ω ↦ fbmModulus_nonneg B_T 1 h ω
  have hZ₁_meas : AEMeasurable Z₁ P :=
    aemeasurable_fbmModulus hBT.aemeasurable hBT.ae_continuous zero_lt_one hh0
  let B₀ : ℝ := 1 + √(2 * Real.log N)
  have hB₀_ge1 : 1 ≤ B₀ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hZ₁_tail : ∀ y : ℝ, 0 ≤ y →
      P.real {ω | (2 * A) * (B₀ + y) ≤ Z₁ ω} ≤ 4 * Real.exp (-y ^ 2 / 2) :=
    fun y hy ↦ by
      have hae_Z : {ω | (2 * A) * (B₀ + y) ≤ Z₁ ω} ≤ᵐ[P]
          {ω | A * (1 + √(2 * Real.log N) + y) ≤
            (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦ W k ω)} := by
        filter_upwards [hBT.ae_continuous] with ω hcont_T hZ
        have hblk := fbmModulus_one_le_two_mul_sup_blocks hcont_T hh0 N (by omega) hNh
        change (2 * A) * (B₀ + y) ≤ Z₁ ω at hZ
        change A * (1 + √(2 * Real.log N) + y) ≤
          (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦ W k ω)
        have hZ' : Z₁ ω ≤ 2 *
            (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦ W k ω) := hblk
        dsimp [B₀] at hZ; linarith
      exact (measureReal_mono_of_ae hae_Z).trans (union_sup'_tail_le (by omega) hW_tail y hy)
  obtain ⟨hint_Z₁r, hZ₁r_ub⟩ := rpow_integral_le_of_shifted_subgaussian_tail_ge_one hZ₁_nn hZ₁_meas
    hB₀_ge1 (mul_pos zero_lt_two hA_pos) hZ₁_tail hr1
  have hZ₁_ub : (∫ ω, (Z₁ ω) ^ p ∂P) ^ (1 / p) ≤ (2 * A) * B₀ * I_r := by
    have hr_ub : (∫ ω, (Z₁ ω) ^ r ∂P) ^ (1 / r) ≤ (2 * A) * B₀ * I_r := hZ₁r_ub
    rcases le_total 1 p with hp1 | hp1
    · have hrp : r = p := max_eq_left hp1
      simpa only [hrp] using hr_ub
    · have hrp : r = 1 := max_eq_right hp1
      have hZ₁_int : Integrable Z₁ P := by simpa [hrp] using hint_Z₁r
      have hZ₁_int_ub : ∫ ω, Z₁ ω ∂P ≤ (2 * A) * B₀ * I_r := by simpa [hrp] using hr_ub
      set E : ℝ := ∫ ω, Z₁ ω ∂P
      have hE_nn : 0 ≤ E := integral_nonneg_of_ae hZ₁_nn
      rcases hE_nn.eq_or_lt with hE0 | hE_pos
      · have hZ₁_zero : Z₁ =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hZ₁_nn hZ₁_int).mp hE0.symm
        have hp_zero : ∫ ω, (Z₁ ω) ^ p ∂P = 0 := by
          refine integral_eq_zero_of_ae (hZ₁_zero.mono fun ω (hω : Z₁ ω = 0) ↦ ?_)
          simp [hω, Real.zero_rpow hp.ne']
        rw [hp_zero, Real.zero_rpow (one_div_ne_zero hp.ne')]
        positivity
      · have hint_Zp : Integrable (fun ω ↦ (Z₁ ω) ^ p) P := by
          refine (hZ₁_int.add (integrable_const (1 : ℝ))).mono'
            ((Real.continuous_rpow_const hp.le).measurable.comp_aemeasurable
              hZ₁_meas).aestronglyMeasurable ?_
          filter_upwards [hZ₁_nn] with ω hω
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hω p)]
          simp only [Pi.add_apply]
          rcases le_total (Z₁ ω) 1 with h1 | h1
          · linarith [Real.rpow_le_one hω h1 hp.le]
          · linarith [Real.rpow_le_self_of_one_le h1 hp1]
        have hyoung_ae : ∀ᵐ ω ∂P,
            (Z₁ ω) ^ p / E ^ p ≤ p * (Z₁ ω / E) + (1 - p) * 1 := by
          filter_upwards [hZ₁_nn] with ω hω
          rw [← Real.div_rpow hω hE_nn]
          have hgm := Real.geom_mean_le_arith_mean2_weighted hp.le (sub_nonneg.mpr hp1)
            (div_nonneg hω hE_nn) zero_le_one (add_sub_cancel p 1)
          simpa using hgm
        have hint_lhs : Integrable (fun ω ↦ (Z₁ ω) ^ p / E ^ p) P := hint_Zp.div_const _
        have hint_rhs : Integrable (fun ω ↦ p * (Z₁ ω / E) + (1 - p) * 1) P :=
          ((hZ₁_int.div_const E).const_mul p).add (integrable_const _)
        have hmono := integral_mono_ae hint_lhs hint_rhs hyoung_ae
        rw [integral_div, integral_add (((hZ₁_int.div_const E).const_mul p)) (integrable_const _),
          integral_const_mul, integral_div, integral_const, probReal_univ, smul_eq_mul,
          mul_one, div_self hE_pos.ne'] at hmono
        have hZp_le : ∫ ω, (Z₁ ω) ^ p ∂P ≤ E ^ p :=
          (div_le_one (by positivity)).mp (by linarith)
        calc (∫ ω, (Z₁ ω) ^ p ∂P) ^ (1 / p) ≤ (E ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow
                (integral_nonneg_of_ae (hZ₁_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p))
                hZp_le (one_div_nonneg.mpr hp.le)
          _ = E := by rw [← Real.rpow_mul hE_nn, mul_one_div_cancel hp.ne', Real.rpow_one]
          _ ≤ (2 * A) * B₀ * I_r := hZ₁_int_ub
  have hscale_eq : (fun ω ↦ (fbmModulus B T δ ω) ^ p) =
      fun ω ↦ (T ^ (α / 2)) ^ p * (Z₁ ω) ^ p := by
    ext ω; dsimp only [Z₁]
    rw [fbmModulus_eq_rpow_mul B α hT δ ω, Real.mul_rpow (Real.rpow_nonneg hT.le _)
      (fbmModulus_nonneg _ _ _ _)]
  have hint_Zp_orig : Integrable (fun ω ↦ (fbmModulus B T δ ω) ^ p) P := by
    rw [hscale_eq]
    rcases le_total 1 p with hp1 | hp1
    · have hrp : r = p := max_eq_left hp1
      exact (hrp ▸ hint_Z₁r).const_mul _
    · have hrp : r = 1 := max_eq_right hp1
      have hZ₁_int : Integrable Z₁ P := by simpa [hrp] using hint_Z₁r
      refine ((hZ₁_int.add (integrable_const (1 : ℝ))).const_mul ((T ^ (α / 2)) ^ p)).mono'
        (((Real.continuous_rpow_const hp.le).measurable.comp_aemeasurable
          hZ₁_meas).const_mul _).aestronglyMeasurable ?_
      filter_upwards [hZ₁_nn] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hω p))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [Pi.add_apply]
      rcases le_total (Z₁ ω) 1 with h1 | h1
      · linarith [Real.rpow_le_one hω h1 hp.le]
      · linarith [Real.rpow_le_self_of_one_le h1 hp1]
  refine ⟨hint_Zp_orig, ?_⟩
  have hA_le : 2 * A ≤ 2 * (4 ^ (α / 2) * K_sup) * h ^ (α / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) h2N_le (half_pos hα0).le
    rw [Real.mul_rpow (by norm_num) hh0.le] at hpow
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hpow hK_pos.le]
  have hB₀_le : B₀ ≤ 4 * √(|Real.log h|) := by
    have he_lt4 : Real.exp 1 < 4 := by
      have hb := Real.exp_bound (x := 1) (n := 4) (by norm_num)
      rw [abs_le] at hb
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb
      linarith
    have hlog_gt1 : 1 < Real.log (h⁻¹) := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (he_lt4.trans hinv_gt4)
    have habs_log : |Real.log h| = Real.log (h⁻¹) := by
      have hneg : Real.log h < 0 := by
        have := Real.log_inv h; linarith
      rw [abs_of_neg hneg, Real.log_inv]
    have hlogN_le : Real.log N ≤ 2 * Real.log (h⁻¹) := by
      calc Real.log N ≤ Real.log (h⁻¹) := Real.log_le_log hN_pos hN_le
        _ ≤ 2 * Real.log (h⁻¹) := by linarith
    have hsqrt_le : √(2 * Real.log N) ≤ 2 * √(Real.log (h⁻¹)) := by
      calc √(2 * Real.log N) ≤ √(4 * Real.log (h⁻¹)) := Real.sqrt_le_sqrt (by linarith)
        _ = √4 * √(Real.log (h⁻¹)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * √(Real.log (h⁻¹)) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h1_le_sqrt : 1 ≤ √(Real.log (h⁻¹)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_gt1.le
    dsimp [B₀]; rw [habs_log]; linarith
  calc (∫ ω, (fbmModulus B T δ ω) ^ p ∂P) ^ (1 / p)
      = ((T ^ (α / 2)) ^ p * ∫ ω, (Z₁ ω) ^ p ∂P) ^ (1 / p) := by
          rw [hscale_eq, integral_const_mul]
    _ = T ^ (α / 2) * (∫ ω, (Z₁ ω) ^ p ∂P) ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity)
            (integral_nonneg_of_ae (hZ₁_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)),
            ← Real.rpow_mul (Real.rpow_nonneg hT.le _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ T ^ (α / 2) * ((2 * A) * B₀ * I_r) :=
          mul_le_mul_of_nonneg_left hZ₁_ub (Real.rpow_nonneg hT.le _)
    _ ≤ T ^ (α / 2) * ((2 * (4 ^ (α / 2) * K_sup) * h ^ (α / 2)) *
          (4 * √(|Real.log h|)) * I_r) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hT.le _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hA_le hB₀_le (by positivity) (by positivity))
            hIr_pos.le
    _ = C_tot * (T ^ (α / 2) * (δ / T) ^ (α / 2)) * √(|Real.log (δ / T)|) := by
          dsimp [C_tot, h]; ring
    _ = C_tot * δ ^ (α / 2) * √(|Real.log (δ / T)|) := by
          rw [Real.div_rpow hδ0.le hT.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hT _).ne']

end FbmModulus


/-- **Lemma 3.2 (, lines 322–330)**: for any `p, T > 0` and `α ∈ (0, 2)`, there
exist constants `C > 0` and `δ₀ > 0` (independent of `B, P` and `δ`) such that for any two-sided
fractional Brownian motion `B` with index `α` under `P` and every `0 < δ < δ₀`,
`(∫ ω, (fbmModulus B T δ ω) ^ p ∂P) ^ (1 / p) ≤ C * δ ^ (α / 2) * √(|Real.log (δ / T)|)`. -/
theorem exists_const_rpow_integral_fbmModulus_le {p T α : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∃ δ₀ > 0, δ₀ < T ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
          Integrable (fun ω ↦ (fbmModulus B T δ ω) ^ p) P ∧
          (∫ ω, (fbmModulus B T δ ω) ^ p ∂P) ^ (1 / p) ≤
            C * δ ^ (α / 2) * √(|Real.log (δ / T)|) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_rpow_integral_fbmModulus_le_of_lt_quarter hp hα0 hα2
  exact ⟨C, hC, T / 4, by linarith, by linarith,
    fun {Ω} _ {P} {B} hB {δ} hδ0 hδ_lt ↦ hbound hT hB hδ0 hδ_lt⟩

/-- **Case-1 counterexample to literal Lemma 3.2 (, line 328 of
`speed_of_convergence_piterbarg_01_11_2022.tex`)**: the literal statement writes
`√(Real.log |δ / T|)` rather than `√(|Real.log (δ / T)|)`. For every `p, T > 0` and
`α ∈ (0, 2)`, taking `0 < δ < min δ₀ (T / 4)` yields `|δ / T| < 1`, so `Real.log |δ / T| < 0`
and `√(Real.log |δ / T|) = 0`, whereas the `L^p` modulus of continuity of a two-sided
fractional Brownian motion on `[0, T]` is strictly positive. -/
theorem not_literal_lemma_3_2_log_abs_inside {p T α : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hα0 : 0 < α) (hα2 : α < 2) :
    ¬ (∃ C > 0, ∃ δ₀ > 0,
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
          (∫ ω, (fbmModulus B T δ ω) ^ p ∂P) ^ (1 / p) ≤
            C * δ ^ (α / 2) * √(Real.log |δ / T|)) := by
  rintro ⟨C, _, δ₀, hδ₀, hle⟩
  obtain ⟨B, hB, hcont⟩ :=
    exists_continuous_isTwoSidedFBM (H := α / 2) (half_pos hα0) (by linarith)
  let P : Measure (ℝ → ℝ) := gaussianProcessLaw 0 (twoSidedFbmCov (α / 2))
    (isCovarianceKernel_twoSidedFbmCov (half_pos hα0) (by linarith))
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let δ : ℝ := min (δ₀ / 2) (T / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by linarith)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ_lt_quarter : δ < T / 4 := (min_le_right _ _).trans_lt (by linarith)
  have hδ_lt_T : δ < T := hδ_lt_quarter.trans (by linarith)
  have hlog_neg : Real.log |δ / T| < 0 := by
    rw [abs_of_pos (div_pos hδ_pos hT)]
    exact Real.log_neg (div_pos hδ_pos hT) ((div_lt_one hT).mpr hδ_lt_T)
  have hsqrt_zero : √(Real.log |δ / T|) = 0 := Real.sqrt_eq_zero_of_nonpos hlog_neg.le
  obtain ⟨_, _, hbound_mod⟩ := exists_const_rpow_integral_fbmModulus_le_of_lt_quarter hp hα0 hα2
  have hint_mod : Integrable (fun ω ↦ (fbmModulus B T δ ω) ^ p) P :=
    (hbound_mod hT hB hδ_pos hδ_lt_quarter).1
  have hmod_ge : ∀ ω, |B δ ω - B 0 ω| ^ p ≤ (fbmModulus B T δ ω) ^ p := fun ω ↦ by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
    have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
      isCompact_Icc.prod isCompact_Icc
    have hcont_diff : ContinuousOn (fun q : ℝ × ℝ ↦ |B q.1 ω - B q.2 ω|)
        (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
      (((hcont ω).comp continuous_fst).sub ((hcont ω).comp continuous_snd)).abs.continuousOn
    obtain ⟨M, hM⟩ := hcomp.bddAbove_image hcont_diff
    have hbdd : BddAbove ((fun q : ℝ × ℝ ↦ |B q.1 ω - B q.2 ω|) ''
        {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 T ∧ q.2 ∈ Set.Icc 0 T ∧ |q.1 - q.2| ≤ δ}) :=
      ⟨M, by rintro _ ⟨q, hq, rfl⟩; exact hM ⟨q, ⟨hq.1, hq.2.1⟩, rfl⟩⟩
    rw [fbmModulus_def]
    refine le_csSup hbdd ⟨(δ, 0), ⟨⟨hδ_pos.le, hδ_lt_T.le⟩, ⟨le_rfl, hT.le⟩, ?_⟩, rfl⟩
    rw [sub_zero, abs_of_pos hδ_pos]
  have hnot_ae_zero : ¬ ∀ᵐ ω ∂P, (fbmModulus B T δ ω) ^ p = 0 := by
    intro hae
    have hae_diff : ∀ᵐ ω ∂P, (B δ ω - B 0 ω) ^ 2 = 0 := by
      filter_upwards [hae] with ω hω
      have h0 : |B δ ω - B 0 ω| ^ p = 0 :=
        le_antisymm (hω ▸ hmod_ge ω) (Real.rpow_nonneg (abs_nonneg _) _)
      have habs0 : |B δ ω - B 0 ω| = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) p).ne' h0
      simp [sub_eq_zero.mp (abs_eq_zero.mp habs0)]
    have hint_zero : ∫ ω, (B δ ω - B 0 ω) ^ 2 ∂P = 0 := by
      rw [integral_congr_ae hae_diff, integral_zero]
    have hint_pos : 0 < ∫ ω, (B δ ω - B 0 ω) ^ 2 ∂P := by
      rw [hB.integral_sub_sq (half_pos hα0).ne' 0 δ, sub_zero, abs_of_pos hδ_pos,
        show 2 * (α / 2) = α by ring]
      exact Real.rpow_pos_of_pos hδ_pos α
    linarith
  have hint_pos : 0 < ∫ ω, (fbmModulus B T δ ω) ^ p ∂P := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (.of_forall fun ω ↦ Real.rpow_nonneg (fbmModulus_nonneg B T δ ω) p) hint_mod).mpr ?_
    rw [pos_iff_ne_zero]
    intro hzero
    exact hnot_ae_zero (ae_iff.mpr (by simpa [Function.support] using hzero))
  have hlhs_pos : 0 < (∫ ω, (fbmModulus B T δ ω) ^ p ∂P) ^ (1 / p) :=
    Real.rpow_pos_of_pos hint_pos (1 / p)
  have hle_δ := hle hB hδ_pos hδ_lt_δ₀
  rw [hsqrt_zero, mul_zero] at hle_δ
  linarith

end Papers.arxiv_2209_13972

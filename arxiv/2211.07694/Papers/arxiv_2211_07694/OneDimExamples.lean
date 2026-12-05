module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.OneDimRisk
public import Papers.arxiv_2211_07694.PartialOT
import PaperLib.Probability.ConvexOrder.ComonotoneMax
import PaperLib.Probability.Decision.RiskMeasure
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# One-Dimensional Spectral Risk Examples (Section 4, Examples 23–25)

This module formalizes Examples 23–25 of Section 4 of Ennaji–Mérigot–Nenna–Pass
(`arXiv:2211.07694v1`) under standard Lean axioms, together with genuine-carrier counterexamples
for the Expected Shortfall claim in Example 24 and the monotonicity/smoothness claims in
Example 25. Subsection 4.1 (maximal river flow) is formalized in
`Papers.«arxiv-2211.07694».OneDimRiverFlow`.

## Main declarations

* **Example 23 (additive portfolio)**: `isSupermodularOn_sum`, `isCoordStrictMonoWrt_sum`,
  `isOptimalRiskCoupling_sum`, `maxSpectralRisk_sum_eq_sum_spectralRiskMeasure`,
  `spectralRiskMeasure_map_sum_le`.
* **Example 24 (pairwise squared differences & Wasserstein barycenter equivalence)**:
  `negSqDiffSum`, `negSqDiffSum_eq_sumSq_sub`, `isStrictlySupermodularOn_negSqDiffSum`,
  `isOptimalRiskCoupling_const_one_negSqDiffSum`,
  `counterexample_example24_expectedShortfall_nonoptimal_comonotone`.
* **Example 25 (quadratic variance, convex sums, and basket call options)**:
  `isStrictlySupermodularOn_sq_sum`, `isCoordStrictMonoWrt_sq_sum`,
  `integral_negSqDiffSum_eq_variance_sub`, `isSupermodularOn_comp_sum`,
  `spectralRiskMeasure_map_comp_sum_le`, `isOptimalRiskCoupling_comp_sum`,
  `maxSpectralRisk_comp_sum_eq_integral`, `isOptimalRiskCoupling_sq_sum`,
  `maxSpectralRisk_sq_sum_eq_integral`, `isOptimalRiskCoupling_basketCallOption`,
  `counterexample_example25_sq_sum_signed`, `counterexample_example25_convex_nonmonotone`.

## Source correspondence

* Section 4, Example 23 (`main.tex` L681–692): `isSupermodularOn_sum`,
  `isCoordStrictMonoWrt_sum`, `isOptimalRiskCoupling_sum`,
  `maxSpectralRisk_sum_eq_sum_spectralRiskMeasure`, `spectralRiskMeasure_map_sum_le`.
* Section 4, Example 24 (`main.tex` L694–699): `negSqDiffSum`, `negSqDiffSum_eq_sumSq_sub`,
  `isStrictlySupermodularOn_negSqDiffSum`, `isOptimalRiskCoupling_const_one_negSqDiffSum`,
  `counterexample_example24_expectedShortfall_nonoptimal_comonotone`.
* Section 4, Example 25 (`main.tex` L702–709): `isStrictlySupermodularOn_sq_sum`,
  `isCoordStrictMonoWrt_sq_sum`, `integral_negSqDiffSum_eq_variance_sub`,
  `isSupermodularOn_comp_sum`, `spectralRiskMeasure_map_comp_sum_le`,
  `isOptimalRiskCoupling_comp_sum`, `maxSpectralRisk_comp_sum_eq_integral`,
  `isOptimalRiskCoupling_sq_sum`, `maxSpectralRisk_sq_sum_eq_integral`,
  `isOptimalRiskCoupling_basketCallOption`, `counterexample_example25_sq_sum_signed`,
  `counterexample_example25_convex_nonmonotone`.

## Formalization notes

* Section 4, Example 24 (`main.tex` L694–699, `arXiv:2211.07694v1`):
  While `negSqDiffSum x = - ∑_{i < j} (x i - x j)^2` is strictly supermodular so the comonotone
  coupling solves the `α ≡ 1` Wasserstein barycenter case
  (`isOptimalRiskCoupling_const_one_negSqDiffSum`), `negSqDiffSum` is not coordinatewise monotone,
  so Theorem 22 does not apply when `α = α_{m₀}` (`0 < m₀ < 1`). For `d = 2`, `m₀ = 1 / 2`,
  `μ₀ = (1/2)(δ₀ + δ₁)` on `[0, 1]`, and `μ₁ = (1/2)(δ₁ + δ₂)` on `[1, 2]`, the comonotone
  coupling attains `-1` whereas the anti-comonotone coupling attains `0 > -1`
  (`counterexample_example24_expectedShortfall_nonoptimal_comonotone`).
* Section 4, Example 25 (`main.tex` L702–709, `arXiv:2211.07694v1`):
  On signed domains (`∑ a_i < 0`) for `b(x) = (∑ x_i)^2` and for general convex `H : ℝ → ℝ` in
  `b(x) = H(∑ x_i)`, `b` need not be `C^2` (as in `max (z - K) 0`) and need not be coordinatewise
  monotone, so Theorem 22 does not apply and the quantile-integral formula eq. (10) fails when
  `H` is not nondecreasing on `[∑ a_i, ∑ b_i]` (`16 ≠ 4` in
  `counterexample_example25_sq_sum_signed`; `0 ≠ -2` in
  `counterexample_example25_convex_nonmonotone`). Nevertheless, `sComonotoneCoupling Set.univ μ`
  remains optimal unconditionally for every convex `H` via convex order
  (`isOptimalRiskCoupling_comp_sum`, `isOptimalRiskCoupling_sq_sum`), and eq. (10) holds under the
  sharp condition `MonotoneOn H (Set.Icc (∑ i, a i) (∑ i, b i))` (or `0 ≤ ∑ i, a i` for
  `(∑ x_i)^2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 1. Example 23: Additive portfolio `b(x) = ∑ i, x i` -/

private lemma partialDeriv_sum {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    partialDeriv j (fun y : Fin d → ℝ ↦ ∑ i, y i) x = 1 := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin d, ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i
  have hL : (fun y : Fin d → ℝ ↦ ∑ i, y i) = L := by
    ext y; simp [L]
  rw [partialDeriv_apply, hL, L.hasFDerivAt.fderiv]
  simp [L]

private lemma mixedPartial_sum {d : ℕ} (i j : Fin d) (x : Fin d → ℝ) :
    mixedPartial i j (fun y : Fin d → ℝ ↦ ∑ k, y k) x = 0 := by
  rw [mixedPartial_apply, show partialDeriv j (fun y : Fin d → ℝ ↦ ∑ k, y k) =
      Function.const _ (1 : ℝ) from funext (partialDeriv_sum j), fderiv_const]
  simp

/-- **Example 23 (supermodularity)**: the additive portfolio payout `x ↦ ∑ i, x i` is
supermodular on every coordinate box `box a b`. -/
theorem isSupermodularOn_sum {d : ℕ} (a b : Fin d → ℝ) :
    IsSupermodularOn a b (fun x : Fin d → ℝ ↦ ∑ i, x i) := by
  rw [isSupermodularOn_iff, isC2OnBox_iff]
  refine ⟨fun x _ ↦ ?_, fun i j _ x _ ↦ by rw [mixedPartial_sum]⟩
  exact (ContDiff.sum fun i _ ↦ contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).contDiffAt

/-- **Example 23 (strict coordinate monotonicity)**: the additive portfolio payout `x ↦ ∑ i, x i`
is strictly coordinatewise increasing on every coordinate box `box a b`. -/
theorem isCoordStrictMonoWrt_sum {d : ℕ} (a b : Fin d → ℝ) :
    IsCoordStrictMonoWrt a b Set.univ (fun x : Fin d → ℝ ↦ ∑ i, x i) := by
  rw [isCoordStrictMonoWrt_iff]
  intro i
  refine ⟨fun _ x _ y _ hother hlt ↦ ?_, fun hni ↦ absurd (Set.mem_univ i) hni⟩
  have heq_erase : ∑ k ∈ Finset.univ.erase i, x k = ∑ k ∈ Finset.univ.erase i, y k :=
    Finset.sum_congr rfl fun k hk ↦ hother k (Finset.ne_of_mem_erase hk)
  have hx := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  have hy := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
  linarith

private lemma isCoordMonotoneWrt_of_strictMono {d : ℕ} {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf : IsCoordStrictMonoWrt a b S_pos f) :
    IsCoordMonotoneWrt a b S_pos f := by
  rw [isCoordMonotoneWrt_iff]
  intro j
  refine ⟨fun hj x hx y hy hother hle ↦ ?_, fun hnj x hx y hy hother hle ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rw [show x = y from funext fun k ↦ if hk : k = j then hk ▸ heq else hother k hk]
    · exact ((isCoordStrictMonoWrt_iff.mp hf j).1 hj x hx y hy hother hlt).le
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rw [show x = y from funext fun k ↦ if hk : k = j then hk ▸ heq else hother k hk]
    · exact ((isCoordStrictMonoWrt_iff.mp hf j).2 hnj x hx y hy hother hlt).le

private lemma measurable_sum_real (d : ℕ) :
    Measurable (fun x : Fin d → ℝ ↦ ∑ j, x j) :=
  Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j

private lemma isCompact_box_ex {d : ℕ} (a b : Fin d → ℝ) : IsCompact (box a b) :=
  box_def a b ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma integrable_of_continuous_box_ex {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    {γ : Measure (Fin d → ℝ)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    Integrable f γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hon : IntegrableOn f (box a b) γ :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_box_ex a b)
  have hae : ∀ᵐ y ∂γ, y ∈ box a b := by
    rw [ae_iff]
    have hsub : (box a b)ᶜ ⊆ ⋃ j : Fin d, Function.eval j ⁻¹' (Set.Icc (a j) (b j))ᶜ :=
      fun y hy ↦ by
        rw [Set.mem_compl_iff, mem_box_iff, not_forall] at hy; exact Set.mem_iUnion.mpr hy
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Icc.compl, hγ.marginal_eq j,
      prob_compl_eq_zero_iff measurableSet_Icc]
    exact hsupp j
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hon
  exact ⟨hf_cont.measurable.aestronglyMeasurable, hon.hasFiniteIntegral⟩

private lemma integrable_id_of_Icc_ex {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b) = 1) : Integrable id ν := by
  have hon : IntegrableOn id (Set.Icc a b) ν :=
    continuousOn_id.integrableOn_compact isCompact_Icc
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc a b :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hsupp)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hon

/-- **Example 23 (optimality)**: for `d ≥ 1`, any bounded spectral function `α`, and compactly
supported marginals `μ j` on `[a j, b j]`, the classical comonotone coupling
`sComonotoneCoupling Set.univ μ` maximizes `maxSpectralRisk α (fun x ↦ ∑ j, x j) μ`. -/
theorem isOptimalRiskCoupling_sum {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    IsOptimalRiskCoupling α (fun x : Fin d → ℝ ↦ ∑ j, x j) μ
      (sComonotoneCoupling Set.univ μ) :=
  isOptimalRiskCoupling_sComonotoneCoupling hα (isSupermodularOn_sum a b).isCompatibleWrt_univ
    (isCoordMonotoneWrt_of_strictMono (isCoordStrictMonoWrt_sum a b))
    (measurable_sum_real d) hsupp

/-- **Example 23 (additivity and explicit value formula)**: under the hypotheses of
`isOptimalRiskCoupling_sum`,
`maxSpectralRisk α (fun x ↦ ∑ j, x j) μ = ∑ j, spectralRiskMeasure α (μ j)`, and equals the
integral `∫ m in Set.Ioo 0 1, α m * ∑ j, (μ j).quantile m`. -/
theorem maxSpectralRisk_sum_eq_sum_spectralRiskMeasure {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    maxSpectralRisk α (fun x : Fin d → ℝ ↦ ∑ j, x j) μ =
        ∫ m in Set.Ioo (0 : ℝ) 1, α m * ∑ j : Fin d, (μ j).quantile m ∧
      maxSpectralRisk α (fun x : Fin d → ℝ ↦ ∑ j, x j) μ =
        ∑ j : Fin d, ProbabilityTheory.spectralRiskMeasure α (μ j) := by
  have hval := maxSpectralRisk_eq_integral_comonotone hα
    (isSupermodularOn_sum a b).isCompatibleWrt_univ
    (isCoordMonotoneWrt_of_strictMono (isCoordStrictMonoWrt_sum a b))
    (measurable_sum_real d) hsupp
  have hval_q :
      maxSpectralRisk α (fun x : Fin d → ℝ ↦ ∑ j, x j) μ =
        ∫ m in Set.Ioo (0 : ℝ) 1, α m * ∑ j : Fin d, (μ j).quantile m := by
    rw [hval]
    refine setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ ?_
    simp
  have hint_j : ∀ j : Fin d,
      Integrable (fun m ↦ α m * (μ j).quantile m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro j
    have hae_j : ∀ᵐ x ∂(μ j), x ∈ Set.Icc (a j) (b j) :=
      ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (hsupp j))
    let B : ℝ := max |a j| |b j|
    have hmeas : AEStronglyMeasurable (fun m ↦ α m * (μ j).quantile m)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hα.aemeasurable_restrict_Ioo.mul
        (Measure.measurable_quantile (μ j)).aemeasurable).aestronglyMeasurable
    refine Integrable.of_bound hmeas (α 1 * B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
    have hq_mem : (μ j).quantile m ∈ Set.Icc (a j) (b j) :=
      Set.ordConnected_Icc.quantile_mem hae_j hm.1 hm.2
    have hq_bd : |(μ j).quantile m| ≤ B := abs_le.mpr
      ⟨by linarith [neg_abs_le (a j), le_max_left |a j| |b j|, hq_mem.1],
       by linarith [le_abs_self (b j), le_max_right |a j| |b j|, hq_mem.2]⟩
    have hα_bd := hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm)
    have hα_nn : 0 ≤ α m := (isBoundedSpectralFunction_iff.mp hα).1 m (Set.Ioo_subset_Icc_self hm)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_nn]
    exact mul_le_mul hα_bd.2 hq_bd (abs_nonneg _) (hα_nn.trans hα_bd.2)
  have hsum_eq :
      (∫ m in Set.Ioo (0 : ℝ) 1, α m * ∑ j : Fin d, (μ j).quantile m) =
        ∑ j : Fin d, ProbabilityTheory.spectralRiskMeasure α (μ j) := by
    have hmul : (fun m ↦ α m * ∑ j : Fin d, (μ j).quantile m) =
        fun m ↦ ∑ j : Fin d, α m * (μ j).quantile m := funext fun m ↦ Finset.mul_sum _ _ _
    rw [hmul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ProbabilityTheory.spectralRiskMeasure_apply]
  exact ⟨hval_q, hval_q.trans hsum_eq⟩

/-- **Example 23 (subadditivity for arbitrary couplings)**: for `d ≥ 1`, any bounded spectral
function `α`, integrable marginals `μ j`, and any coupling `γ` of `μ`,
`spectralRiskMeasure α (γ.map (fun x ↦ ∑ j, x j)) ≤ ∑ j, spectralRiskMeasure α (μ j)`. -/
theorem spectralRiskMeasure_map_sum_le {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hμ_int : ∀ j, Integrable id (μ j))
    {γ : Measure (Fin d → ℝ)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    ProbabilityTheory.spectralRiskMeasure α (γ.map (fun x : Fin d → ℝ ↦ ∑ j, x j)) ≤
      ∑ j : Fin d, ProbabilityTheory.spectralRiskMeasure α (μ j) := by
  let b : (Fin d → ℝ) → ℝ := fun x ↦ ∑ j, x j
  have hb_meas : Measurable b := measurable_sum_real d
  have hb_int : Integrable b γ :=
    integrable_finsetSum Finset.univ fun j _ ↦
      memLp_one_iff_integrable.mp (hγ.memLp_comp_eval j (memLp_one_iff_integrable.mpr (hμ_int j)))
  obtain ⟨π, hπ_coup, htail, _, hmono2D⟩ :=
    exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D α hb_meas hγ
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have _ : IsProbabilityMeasure (γ.map b) :=
    ⟨by rw [Measure.map_apply hb_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have hpi_int_j (j : Fin d) :
      Integrable (fun x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ
          (fun _ : Fin d ↦ ℝ) i ↦
        headCoord x * tailCoords x j) π := by
    have h0_eq : (π.map (headCoord (X := fun _ : Fin d ↦ ℝ))) = spectralMeasure α := by
      rw [headCoord_eq_eval]
      exact (hπ_coup.marginal_eq 0).trans (augMarginals_zero α μ)
    have h0_bdd : ∀ᵐ a ∂(spectralMeasure α), a ∈ Set.Icc (α 0) (α 1) := by
      rw [spectralMeasure_def]
      exact (ae_map_iff hα.aemeasurable_restrict_Ioo measurableSet_Icc).mpr
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ hm ↦
          hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm))
    have hpi_0 : ∀ᵐ x ∂π, headCoord (X := fun _ : Fin d ↦ ℝ) x ∈ Set.Icc (α 0) (α 1) :=
      (⟨measurable_headCoord, h0_eq⟩ :
        MeasurePreserving headCoord π (spectralMeasure α)).quasiMeasurePreserving.ae
        h0_bdd
    have hj_eq : (π.map (fun x ↦ tailCoords (X := fun _ : Fin d ↦ ℝ) x j)) = μ j := by
      change π.map (Function.eval j.succ) = μ j
      exact (hπ_coup.marginal_eq j.succ).trans (augMarginals_succ α μ j)
    have hj_int : Integrable (fun x ↦ tailCoords (X := fun _ : Fin d ↦ ℝ) x j) π :=
      (⟨measurable_pi_apply j.succ, hj_eq⟩ : MeasurePreserving
        (fun x ↦ tailCoords (X := fun _ : Fin d ↦ ℝ) x j) π (μ j)).integrable_comp_of_integrable
        (hμ_int j)
    let M : ℝ := max |α 0| |α 1|
    refine (hj_int.norm.const_mul M).mono'
      ((measurable_headCoord.mul (measurable_pi_apply j.succ)).aestronglyMeasurable) ?_
    filter_upwards [hpi_0] with x hx0
    have h0_bd : |headCoord (X := fun _ : Fin d ↦ ℝ) x| ≤ M := abs_le.mpr
      ⟨by linarith [neg_abs_le (α 0), le_max_left |α 0| |α 1|, hx0.1],
       by linarith [le_abs_self (α 1), le_max_right |α 0| |α 1|, hx0.2]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h0_bd le_rfl (abs_nonneg _) (by positivity)
  have hpi_eq_sum :
      ∫ x, effectiveSurplus b x ∂π =
        ∑ j : Fin d, ∫ x, headCoord x * tailCoords x j ∂π := by
    have hfun : effectiveSurplus b =
        fun x ↦ ∑ j : Fin d, headCoord x * tailCoords x j := by
      ext x; rw [effectiveSurplus_eq_mul]; dsimp [b]; rw [Finset.mul_sum]
    rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ hpi_int_j j]
  have hpair_le (j : Fin d) :
      ∫ x, headCoord x * tailCoords x j ∂π ≤ ProbabilityTheory.spectralRiskMeasure α (μ j) := by
    let proj : (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i) →
        ℝ × ℝ := fun x ↦ (headCoord x, tailCoords x j)
    have hproj_m : Measurable proj :=
      measurable_headCoord.prodMk (measurable_pi_apply j.succ)
    have hcoup : TauCeti.IsCoupling (π.map proj) (spectralMeasure α) (μ j) :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst hproj_m]
          change π.map headCoord = spectralMeasure α
          rw [headCoord_eq_eval]
          exact (hπ_coup.marginal_eq 0).trans (augMarginals_zero α μ),
       by rw [Measure.snd, Measure.map_map measurable_snd hproj_m]
          change π.map (Function.eval j.succ) = μ j
          exact (hπ_coup.marginal_eq j.succ).trans (augMarginals_succ α μ j)⟩
    have him := integral_map (f := fun z : ℝ × ℝ ↦ z.1 * z.2) hproj_m.aemeasurable
      (measurable_fst.mul measurable_snd).aestronglyMeasurable (μ := π)
    change ∫ x, (fun z : ℝ × ℝ ↦ z.1 * z.2) (proj x) ∂π ≤ _
    rw [← him]
    exact integral_mul_le_spectralRiskMeasure hα (hμ_int j) hcoup
  have heq_sr := (integral_effectiveSurplus_eq_spectralRiskMeasure_iff hα hb_meas hπ_coup
    (htail.symm ▸ hb_int)).mpr hmono2D
  change ∫ x, effectiveSurplus b x ∂π =
    ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π : Measure (Fin d → ℝ)).map b)
    at heq_sr
  rw [htail] at heq_sr
  exact heq_sr.symm.trans_le (hpi_eq_sum.symm ▸ Finset.sum_le_sum fun j _ ↦ hpair_le j)

/-! ### 2. Example 24: Pairwise squared differences and Wasserstein barycenter equivalence -/

/-- The pairwise negative squared difference surplus `- ∑_{i < j} (x i - x j)^2` from Example 24
(`main.tex` line 694). -/
def negSqDiffSum {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  - ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2

/-- Definitional equality for `negSqDiffSum`. -/
theorem negSqDiffSum_def {d : ℕ} (x : Fin d → ℝ) :
    negSqDiffSum x = - ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
  rfl

/-- Pointwise evaluation of `negSqDiffSum`. -/
@[simp, grind =]
theorem negSqDiffSum_apply {d : ℕ} (x : Fin d → ℝ) :
    negSqDiffSum x = - ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
  rfl

/-- Algebraic identity equating `- ∑_{i < j} (x i - x j)^2` with `(∑ i, x i)^2 - d * ∑ i, x i^2`.
-/
theorem negSqDiffSum_eq_sumSq_sub {d : ℕ} (x : Fin d → ℝ) :
    negSqDiffSum x = (∑ i : Fin d, x i) ^ 2 - (d : ℝ) * ∑ i : Fin d, x i ^ 2 := by
  induction d with
  | zero => simp [negSqDiffSum]
  | succ n ih =>
    let y : Fin n → ℝ := fun i ↦ x i.castSucc
    have hsplit_inner (i : Fin (n + 1)) :
        ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 =
          Fin.lastCases 0 (fun i' ↦ (∑ j' ∈ Finset.Ioi i', (y i' - y j') ^ 2) +
            (y i' - x (Fin.last n)) ^ 2) i := by
      refine Fin.lastCases ?_ ?_ i
      · have h_empty : Finset.Ioi (Fin.last n) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
            (Finset.mem_Ioi.mp hj).not_ge (Fin.le_last j)
        rw [h_empty, Finset.sum_empty, Fin.lastCases_last]
      · intro i'
        have hIoi : Finset.Ioi i'.castSucc =
            insert (Fin.last n) ((Finset.Ioi i').map Fin.castSuccEmb) := by
          ext k
          refine Fin.lastCases ?_ ?_ k
          · simp [Fin.castSucc_lt_last]
          · intro k'
            simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map,
              Fin.coe_castSuccEmb, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff,
              Fin.castSucc_ne_last, false_or]
            exact ⟨fun h ↦ ⟨k', h, rfl⟩, fun ⟨r, hr, heq⟩ ↦ heq ▸ hr⟩
        rw [hIoi, Finset.sum_insert (by simp), Finset.sum_map, add_comm]
        simp only [Fin.lastCases_castSucc, Fin.coe_castSuccEmb, y]
    have hsum_neg :
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 =
          (∑ i' : Fin n, ∑ j' ∈ Finset.Ioi i', (y i' - y j') ^ 2) +
            ∑ i' : Fin n, (y i' - x (Fin.last n)) ^ 2 := by
      simp_rw [hsplit_inner]
      rw [Fin.sum_univ_castSucc, Fin.lastCases_last, add_zero]
      simp only [Fin.lastCases_castSucc, Finset.sum_add_distrib]
    have h_ih := ih y
    rw [negSqDiffSum_apply] at h_ih
    have hsum_x : ∑ i : Fin (n + 1), x i = (∑ i' : Fin n, y i') + x (Fin.last n) :=
      Fin.sum_univ_castSucc x
    have hsum_sq : ∑ i : Fin (n + 1), x i ^ 2 = (∑ i' : Fin n, y i' ^ 2) + x (Fin.last n) ^ 2 :=
      Fin.sum_univ_castSucc (fun i ↦ x i ^ 2)
    have hcross : ∑ i' : Fin n, (y i' - x (Fin.last n)) ^ 2 =
        ∑ i' : Fin n, y i' ^ 2 - 2 * x (Fin.last n) * (∑ i' : Fin n, y i') +
          (n : ℝ) * x (Fin.last n) ^ 2 := by
      have hexp : ∀ i' : Fin n,
          (y i' - x (Fin.last n)) ^ 2 =
            y i' ^ 2 - 2 * x (Fin.last n) * y i' + x (Fin.last n) ^ 2 := fun i' ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [negSqDiffSum_apply, hsum_neg, hcross, hsum_x, hsum_sq]
    push_cast
    linarith

private lemma partialDeriv_negSqDiffSum {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    partialDeriv j negSqDiffSum x = 2 * (∑ i : Fin d, x i) - 2 * (d : ℝ) * x j := by
  have heq : negSqDiffSum =
      (fun z : Fin d → ℝ ↦ (∑ i, z i) ^ 2) - fun z : Fin d → ℝ ↦ (d : ℝ) * ∑ i, z i ^ 2 :=
    funext negSqDiffSum_eq_sumSq_sub
  let p := fun k : Fin d ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ∑ i : Fin d, p i
  have hL : HasFDerivAt (fun z : Fin d → ℝ ↦ ∑ i, z i) L x := by
    rw [show (fun z : Fin d → ℝ ↦ ∑ i, z i) = L from funext fun z ↦ by simp [L, p]]
    exact L.hasFDerivAt
  have hsq : HasFDerivAt (fun z : Fin d → ℝ ↦ (∑ i, z i) ^ 2)
      ((2 * ∑ i, x i) • L) x :=
    (hL.pow 2).congr_fderiv (by
      ext v
      simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, L, p]
      simp [pow_one])
  have hp_sq (i : Fin d) : HasFDerivAt (fun z : Fin d → ℝ ↦ z i ^ 2) ((2 * x i) • p i) x :=
    ((p i).hasFDerivAt (x := x)).pow 2 |>.congr_fderiv (by
      ext v
      simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, p]
      simp [pow_one])
  have hsum_sq : HasFDerivAt (fun z : Fin d → ℝ ↦ ∑ i, z i ^ 2)
      (∑ i : Fin d, (2 * x i) • p i) x := by
    rw [show (fun z : Fin d → ℝ ↦ ∑ i, z i ^ 2) = ∑ i : Fin d, fun z : Fin d → ℝ ↦ z i ^ 2 from
      funext fun z ↦ (Finset.sum_apply z Finset.univ (fun i z ↦ z i ^ 2)).symm]
    exact HasFDerivAt.sum fun i _ ↦ hp_sq i
  have hfull := hsq.sub (hsum_sq.const_mul (d : ℝ))
  rw [partialDeriv_apply, heq, hfull.fderiv]
  simp only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, L, p,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma mixedPartial_negSqDiffSum {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : Fin d → ℝ) :
    mixedPartial i j negSqDiffSum x = 2 := by
  have hfun : partialDeriv j negSqDiffSum =
      fun z : Fin d → ℝ ↦ 2 * (∑ k : Fin d, z k) - 2 * (d : ℝ) * z j :=
    funext (partialDeriv_negSqDiffSum j)
  let p := fun k : Fin d ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ∑ k : Fin d, p k
  have hL : (fun z : Fin d → ℝ ↦ ∑ k, z k) = L := funext fun z ↦ by simp [L, p]
  have hL_fd : HasFDerivAt (fun z : Fin d → ℝ ↦ ∑ k, z k) L x := by
    rw [hL]; exact L.hasFDerivAt
  have hfd : HasFDerivAt (fun z : Fin d → ℝ ↦ 2 * (∑ k : Fin d, z k) - 2 * (d : ℝ) * z j)
      ((2 : ℝ) • L - (2 * (d : ℝ)) • p j) x := by
    convert (hL_fd.const_mul 2).sub ((p j).hasFDerivAt.const_mul (2 * (d : ℝ))) using 1
    ext z; simp [p]
  rw [mixedPartial_apply, hfun, hfd.fderiv]
  simp [L, p, Pi.single_apply, hij.symm]

/-- **Example 24 (strict supermodularity)**: `negSqDiffSum` is strictly supermodular on every
coordinate box `box a b`. -/
theorem isStrictlySupermodularOn_negSqDiffSum {d : ℕ} (a b : Fin d → ℝ) :
    IsStrictlySupermodularOn a b negSqDiffSum := by
  rw [isStrictlySupermodularOn_iff, isC2OnBox_iff]
  refine ⟨fun x _ ↦ ?_, fun i j hij x _ ↦ ?_⟩
  · have hc2 : ContDiff ℝ 2 (negSqDiffSum : (Fin d → ℝ) → ℝ) := by
      rw [show (negSqDiffSum : (Fin d → ℝ) → ℝ) = fun z : Fin d → ℝ ↦
        - ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (z i - z j) ^ 2 from funext negSqDiffSum_apply]
      fun_prop
    exact hc2.contDiffAt
  · rw [mixedPartial_negSqDiffSum hij x]; norm_num

/-- **Example 24 (`α ≡ 1` Wasserstein barycenter case)**: for `α ≡ 1` and compactly supported
marginals `μ j` on `[a j, b j]`, the comonotone coupling `sComonotoneCoupling Set.univ μ`
maximizes `maxSpectralRisk (fun _ ↦ 1) negSqDiffSum μ` uniquely. -/
theorem isOptimalRiskCoupling_const_one_negSqDiffSum {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    IsOptimalRiskCoupling (fun _ ↦ 1) negSqDiffSum μ (sComonotoneCoupling Set.univ μ) ∧
      (maxSpectralRisk (fun _ ↦ 1) negSqDiffSum μ =
        ∫ m in Set.Ioo (0 : ℝ) 1, negSqDiffSum (fun j ↦ (μ j).quantile m)) ∧
      (∀ γ, IsOptimalRiskCoupling (fun _ ↦ 1) negSqDiffSum μ γ →
        γ = sComonotoneCoupling Set.univ μ) := by
  have hc2 : ContDiff ℝ 2 (negSqDiffSum : (Fin d → ℝ) → ℝ) := by
    rw [show (negSqDiffSum : (Fin d → ℝ) → ℝ) = fun z : Fin d → ℝ ↦
      - ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (z i - z j) ^ 2 from funext negSqDiffSum_apply]
    fun_prop
  have hmeas : Measurable (negSqDiffSum : (Fin d → ℝ) → ℝ) := hc2.continuous.measurable
  have hopt_ot : IsOptimalMultiPlan μ negSqDiffSum (sComonotoneCoupling Set.univ μ) :=
    isOptimalMultiPlan_sComonotoneCoupling_of_strict
      (isStrictlySupermodularOn_negSqDiffSum a b).isStrictlyCompatibleWrt_univ hsupp
  have hval_const : ∀ {γ : Measure (Fin d → ℝ)},
      TauCeti.Measure.IsMultiCoupling γ μ →
      Integrable (negSqDiffSum : (Fin d → ℝ) → ℝ) γ ∧
        ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1) (γ.map negSqDiffSum) =
          ∫ x, negSqDiffSum x ∂γ := fun {γ} hγ ↦ by
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
    have _ : IsProbabilityMeasure (γ.map negSqDiffSum) :=
      ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    have hint : Integrable (negSqDiffSum : (Fin d → ℝ) → ℝ) γ :=
      integrable_of_continuous_box_ex hc2.continuous hsupp hγ
    have hsr : ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1) (γ.map negSqDiffSum) =
        ∫ x, negSqDiffSum x ∂γ := by
      rw [ProbabilityTheory.spectralRiskMeasure_const_one (γ.map negSqDiffSum)]
      change ∫ y, id y ∂(γ.map negSqDiffSum) = ∫ x, negSqDiffSum x ∂γ
      rw [integral_map hmeas.aemeasurable aestronglyMeasurable_id]
      rfl
    exact ⟨hint, hsr⟩
  have hopt_iff : ∀ {γ : Measure (Fin d → ℝ)},
      IsOptimalRiskCoupling (fun _ ↦ 1) negSqDiffSum μ γ ↔
        IsOptimalMultiPlan μ negSqDiffSum γ := fun {γ} ↦ by
    rw [isOptimalRiskCoupling_iff, isOptimalMultiPlan_iff]
    constructor
    · rintro ⟨hγ, hint, hmax⟩
      refine ⟨hγ, hint, fun γ' hγ' hint' ↦ ?_⟩
      have hle := hmax γ' hγ' hint'
      rwa [(hval_const hγ).2, (hval_const hγ').2] at hle
    · rintro ⟨hγ, hint, hmax⟩
      refine ⟨hγ, hint, fun γ' hγ' hint' ↦ ?_⟩
      have hle := hmax γ' hγ' hint'
      rwa [← (hval_const hγ).2, ← (hval_const hγ').2] at hle
  have hopt_risk : IsOptimalRiskCoupling (fun _ ↦ 1) negSqDiffSum μ
      (sComonotoneCoupling Set.univ μ) := hopt_iff.mpr hopt_ot
  have huniq : ∀ γ, IsOptimalRiskCoupling (fun _ ↦ 1) negSqDiffSum μ γ →
      γ = sComonotoneCoupling Set.univ μ := fun γ hγ ↦
    eq_sComonotoneCoupling_of_isOptimalMultiPlan_of_strict
      (isStrictlySupermodularOn_negSqDiffSum a b).isStrictlyCompatibleWrt_univ hsupp
      (hopt_iff.mp hγ)
  have hmax_eq : maxSpectralRisk (fun _ ↦ 1) negSqDiffSum μ =
      ∫ m in Set.Ioo (0 : ℝ) 1, negSqDiffSum (fun j ↦ (μ j).quantile m) := by
    obtain ⟨hc_com, hint_com, hmax_com⟩ := isOptimalRiskCoupling_iff.mp hopt_risk
    have hsup : maxSpectralRisk (fun _ ↦ 1) negSqDiffSum μ =
        ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1)
          ((sComonotoneCoupling Set.univ μ).map negSqDiffSum) := by
      rw [maxSpectralRisk_apply]
      exact IsGreatest.csSup_eq ⟨⟨_, ⟨hc_com, hint_com⟩, rfl⟩,
        fun _ ⟨γ', ⟨hγ', hf'⟩, heq⟩ ↦ heq ▸ hmax_com γ' hγ' hf'⟩
    rw [hsup, (hval_const hc_com).2]
    have hG_m : Measurable (fun m (j : Fin d) ↦ (μ j).quantile m) :=
      Measurable.of_eval fun j ↦ Measure.measurable_quantile (μ j)
    have hcom_u : sComonotoneCoupling Set.univ μ =
        (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun m j ↦ (μ j).quantile m) := by
      rw [sComonotoneCoupling_def]; congr 1; ext m j
      exact comonotoneCoord_of_mem (Set.mem_univ j) m
    rw [hcom_u, integral_map hG_m.aemeasurable hc2.continuous.aestronglyMeasurable]
  exact ⟨hopt_risk, hmax_eq, huniq⟩

private lemma twoPoint_isProbabilityMeasure (u v : ℝ) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

private lemma twoPoint_quantile_eq {u v : ℝ} (huv : u < v) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v).quantile t =
      if t ≤ 1 / 2 then u else v := by
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v
  have _ : IsProbabilityMeasure ν := twoPoint_isProbabilityMeasure u v
  have hcdf : ∀ x : ℝ, cdf ν x = if x < u then 0 else if x < v then 1 / 2 else 1 := fun x ↦ by
    rw [cdf_eq_real, measureReal_def]
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    split_ifs with hxu hxv
    · have hu : u ∉ Set.Iic x := not_le.mpr hxu
      have hv : v ∉ Set.Iic x := not_le.mpr (hxu.trans huv)
      simp [hu, hv]
    · have hu : u ∈ Set.Iic x := le_of_not_gt hxu
      have hv : v ∉ Set.Iic x := not_le.mpr hxv
      simp [hu, hv, ENNReal.toReal_inv]
    · have hu : u ∈ Set.Iic x := le_of_not_gt hxu
      have hv : v ∈ Set.Iic x := le_of_not_gt hxv
      simp [hu, hv, ENNReal.inv_two_add_inv_two]
  change ν.quantile t = if t ≤ 1 / 2 then u else v
  split_ifs with hle
  · refine le_antisymm ((Measure.quantile_le_iff ν ht.1 ht.2).mpr ?_)
      (le_of_not_gt fun hlt ↦ ?_)
    · rw [hcdf u]; simp only [lt_irrefl, ↓reduceIte, huv]; exact hle
    · obtain ⟨y, hyq, hyu⟩ := exists_between hlt
      have hle_c := (Measure.quantile_le_iff ν ht.1 ht.2).mp hyq.le
      rw [hcdf y, ite_eq_left hyu] at hle_c
      linarith [ht.1]
  · push Not at hle
    refine le_antisymm ((Measure.quantile_le_iff ν ht.1 ht.2).mpr ?_)
      (le_of_not_gt fun hlt ↦ ?_)
    · rw [hcdf v]; simp only [not_lt.mpr huv.le, lt_irrefl, ↓reduceIte]; exact ht.2.le
    · obtain ⟨y, hyq, hyv⟩ := exists_between hlt
      have hle_c := (Measure.quantile_le_iff ν ht.1 ht.2).mp hyq.le
      rw [hcdf y] at hle_c
      split_ifs at hle_c <;> linarith [ht.1]

private lemma integral_esHalf_eq_of_eq_Ioo {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ m ∈ Set.Ioo (1 / 2 : ℝ) 1, g m = c) :
    (∫ m in Set.Ioo (0 : ℝ) 1, esSpectrum (1 / 2) m * g m) = c := by
  have hne_half : ({(1 / 2 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    simp only [mem_ae_iff, compl_compl, measure_singleton]
  have hae : (fun m ↦ esSpectrum (1 / 2) m * g m) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun m ↦ (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ 2 * c) m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self hne_half] with m hm hm_ne
    rcases lt_or_gt_of_ne (fun h ↦ hm_ne (by simp [h]) : m ≠ 1 / 2) with hlt | hgt
    · have h0 : esSpectrum (1 / 2) m = 0 := by
        rw [esSpectrum_apply, ite_eq_right_iff]; intro ⟨hc, _⟩; linarith
      rw [h0, zero_mul, Set.indicator_of_notMem (fun hm2 ↦ by linarith [hm2.1])]
    · have h2 : esSpectrum (1 / 2) m = 2 := by
        rw [esSpectrum_apply, ite_eq_left ⟨by linarith, hm.2.le⟩]; norm_num
      rw [hg m ⟨hgt, hm.2⟩, h2,
        Set.indicator_of_mem (s := Set.Ioo (1 / 2 : ℝ) 1) ⟨hgt, hm.2⟩]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo (1 / 2 : ℝ) 1 := by
    ext m; simp only [Set.mem_inter_iff, Set.mem_Ioo]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h⟩⟩
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const,
    smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
  ring

private lemma spectralRiskMeasure_esHalf_twoPoint {u v : ℝ} (huv : u < v) :
    ProbabilityTheory.spectralRiskMeasure (esSpectrum (1 / 2))
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v) = v := by
  rw [ProbabilityTheory.spectralRiskMeasure_apply]
  refine integral_esHalf_eq_of_eq_Ioo fun m hm ↦ ?_
  rw [twoPoint_quantile_eq huv ⟨by linarith [hm.1], hm.2⟩, ite_eq_right (not_le.mpr hm.1)]

private lemma volume_restrict_Ioo_split_half :
    volume.restrict (Set.Ioo (0 : ℝ) 1) =
      volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)) + volume.restrict (Set.Ioo (1 / 2 : ℝ) 1) := by
  have hae : (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      Set.Ioo (0 : ℝ) 1 := by
    have hne : ({(1 / 2 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      simp only [mem_ae_iff, compl_compl, measure_singleton]
    filter_upwards [hne] with m hm
    have hm' : m ≠ 1 / 2 := fun h ↦ hm (by simp [h])
    simp only [Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro (⟨h0, hhalf⟩ | ⟨hhalf, h1⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      rcases lt_or_gt_of_ne hm' with hlt | hgt
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr ⟨hgt, h1⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.2, hy.1]
  rw [← Measure.restrict_congr_set hae, Measure.restrict_union hdisj measurableSet_Ioo]

/-- **Example 24 counterexample for Expected Shortfall (`α = esSpectrum (1 / 2)`)**:
For `d = 2`, `m₀ = 1 / 2`, `μ₀ = (1/2) δ₀ + (1/2) δ₁` on `[0, 1]`, and `μ₁ = (1/2) δ₁ + (1/2) δ₂`
on `[1, 2]`, `negSqDiffSum` is strictly supermodular, yet `sComonotoneCoupling Set.univ μ`
achieves Expected Shortfall `-1` while the anti-comonotone coupling `γ_anti` achieves `0 > -1`, so
`sComonotoneCoupling Set.univ μ` is NOT optimal. -/
theorem counterexample_example24_expectedShortfall_nonoptimal_comonotone :
    let α : ℝ → ℝ := esSpectrum (1 / 2)
    let a : Fin 2 → ℝ := ![0, 1]
    let b : Fin 2 → ℝ := ![1, 2]
    let μ : Fin 2 → Measure ℝ :=
      ![(2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1,
        (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2]
    let γ_anti : Measure (Fin 2 → ℝ) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac ![0, 2] + (2⁻¹ : ℝ≥0∞) • Measure.dirac ![1, 1]
    IsNormalizedBoundedSpectrum α ∧
      IsStrictlySupermodularOn a b negSqDiffSum ∧
      (∀ j, IsProbabilityMeasure (μ j)) ∧
      (∀ j, μ j (Set.Icc (a j) (b j)) = 1) ∧
      TauCeti.Measure.IsMultiCoupling γ_anti μ ∧
      ProbabilityTheory.spectralRiskMeasure α
          ((sComonotoneCoupling Set.univ μ).map negSqDiffSum) = -1 ∧
      ProbabilityTheory.spectralRiskMeasure α (γ_anti.map negSqDiffSum) = 0 ∧
      ¬ IsOptimalRiskCoupling α negSqDiffSum μ (sComonotoneCoupling Set.univ μ) := by
  let α : ℝ → ℝ := esSpectrum (1 / 2)
  let a : Fin 2 → ℝ := ![0, 1]
  let b : Fin 2 → ℝ := ![1, 2]
  let μ : Fin 2 → Measure ℝ :=
    ![(2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1,
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2]
  let γ_anti : Measure (Fin 2 → ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac ![0, 2] + (2⁻¹ : ℝ≥0∞) • Measure.dirac ![1, 1]
  have hα_norm : IsNormalizedBoundedSpectrum α :=
    isNormalizedBoundedSpectrum_esSpectrum ⟨by norm_num, by norm_num⟩
  have hf_ss : IsStrictlySupermodularOn a b negSqDiffSum :=
    isStrictlySupermodularOn_negSqDiffSum a b
  have hprob_μ : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun j ↦ by
    fin_cases j
    · exact twoPoint_isProbabilityMeasure 0 1
    · exact twoPoint_isProbabilityMeasure 1 2
  have hsupp : ∀ j : Fin 2, μ j (Set.Icc (a j) (b j)) = 1 := fun j ↦ by
    fin_cases j
    · simp only [μ, a, b, Fin.zero_eta, Matrix.cons_val_zero, add_apply, smul_apply,
        Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_apply, Set.mem_Icc,
        Pi.one_apply, smul_eq_mul]
      norm_num [ENNReal.inv_two_add_inv_two]
    · simp only [μ, a, b, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_apply,
        smul_apply, Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_apply, Set.mem_Icc,
        Pi.one_apply, smul_eq_mul]
      norm_num [ENNReal.inv_two_add_inv_two]
  have hf_c2 : ContDiff ℝ 2 (negSqDiffSum : (Fin 2 → ℝ) → ℝ) := by
    rw [show (negSqDiffSum : (Fin 2 → ℝ) → ℝ) = fun z ↦
      - ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, (z i - z j) ^ 2 from funext negSqDiffSum_apply]
    fun_prop
  have hf_meas : Measurable (negSqDiffSum : (Fin 2 → ℝ) → ℝ) := hf_c2.continuous.measurable
  have hγ_anti_coup : TauCeti.Measure.IsMultiCoupling γ_anti μ := ⟨fun j ↦ by
    have hj : Measurable (Function.eval j : (Fin 2 → ℝ) → ℝ) := measurable_pi_apply j
    dsimp [γ_anti]
    rw [Measure.map_add _ _ hj, Measure.map_smul _ hj.aemeasurable,
      Measure.map_smul _ hj.aemeasurable, Measure.map_dirac' hj, Measure.map_dirac' hj]
    fin_cases j
    · simp [μ]
    · simp [μ, add_comm]⟩
  have hmap_com : (sComonotoneCoupling Set.univ μ).map negSqDiffSum = Measure.dirac (-1 : ℝ) := by
    have hG_m : Measurable (fun t (j : Fin 2) ↦ comonotoneCoord Set.univ μ j t) :=
      Measurable.of_eval fun j ↦ measurable_comonotoneCoord Set.univ μ j
    rw [sComonotoneCoupling_def, Measure.map_map hf_meas hG_m]
    have hae : (negSqDiffSum ∘ fun t (j : Fin 2) ↦ comonotoneCoord Set.univ μ j t) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (-1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h0t : comonotoneCoord Set.univ μ 0 t = if t ≤ 1 / 2 then 0 else 1 := by
        rw [comonotoneCoord_of_mem (Set.mem_univ 0)]
        exact twoPoint_quantile_eq (by norm_num : (0 : ℝ) < 1) ht
      have h1t : comonotoneCoord Set.univ μ 1 t = if t ≤ 1 / 2 then 1 else 2 := by
        rw [comonotoneCoord_of_mem (Set.mem_univ 1)]
        exact twoPoint_quantile_eq (by norm_num : (1 : ℝ) < 2) ht
      change negSqDiffSum (fun j : Fin 2 ↦ comonotoneCoord Set.univ μ j t) = -1
      rw [negSqDiffSum_apply, Fin.sum_univ_two,
        show Finset.Ioi (0 : Fin 2) = {1} by decide,
        show Finset.Ioi (1 : Fin 2) = ∅ by decide]
      simp only [Finset.sum_empty, add_zero, Finset.sum_singleton, h0t, h1t]
      split_ifs <;> norm_num
    rw [Measure.map_congr hae, Measure.map_const]
    have _ : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    simp
  have hsr_com : ProbabilityTheory.spectralRiskMeasure α
      ((sComonotoneCoupling Set.univ μ).map negSqDiffSum) = -1 := by
    rw [hmap_com,
      ProbabilityTheory.spectralRiskMeasure_dirac (isNormalizedBoundedSpectrum_iff.mp hα_norm).2]
  have hmap_anti : γ_anti.map negSqDiffSum =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-4 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by
    dsimp [γ_anti]
    rw [Measure.map_add _ _ hf_meas, Measure.map_smul _ hf_meas.aemeasurable,
      Measure.map_smul _ hf_meas.aemeasurable, Measure.map_dirac' hf_meas,
      Measure.map_dirac' hf_meas]
    have hv1 : negSqDiffSum (![0, 2] : Fin 2 → ℝ) = -4 := by
      rw [negSqDiffSum_apply, Fin.sum_univ_two,
        show Finset.Ioi (0 : Fin 2) = {1} by decide,
        show Finset.Ioi (1 : Fin 2) = ∅ by decide]
      simp; norm_num
    have hv2 : negSqDiffSum (![1, 1] : Fin 2 → ℝ) = 0 := by
      rw [negSqDiffSum_apply, Fin.sum_univ_two,
        show Finset.Ioi (0 : Fin 2) = {1} by decide,
        show Finset.Ioi (1 : Fin 2) = ∅ by decide]
      simp
    rw [hv1, hv2]
  have hsr_anti : ProbabilityTheory.spectralRiskMeasure α (γ_anti.map negSqDiffSum) = 0 := by
    rw [hmap_anti]
    exact spectralRiskMeasure_esHalf_twoPoint (by norm_num)
  have hnot_opt : ¬ IsOptimalRiskCoupling α negSqDiffSum μ (sComonotoneCoupling Set.univ μ) := by
    intro hopt
    obtain ⟨_, _, hmax⟩ := isOptimalRiskCoupling_iff.mp hopt
    have hint_anti : Integrable (negSqDiffSum : (Fin 2 → ℝ) → ℝ) γ_anti :=
      integrable_of_continuous_box_ex hf_c2.continuous hsupp hγ_anti_coup
    have hle := hmax γ_anti hγ_anti_coup hint_anti
    linarith [hsr_com, hsr_anti]
  exact ⟨hα_norm, hf_ss, hprob_μ, hsupp, hγ_anti_coup, hsr_com, hsr_anti, hnot_opt⟩

/-! ### 3. Example 25: Quadratic variance, convex sums, and basket call options -/

/-- **Example 25 (strict supermodularity of `(∑ i, x i)^2`)**: the quadratic portfolio payout
`x ↦ (∑ i, x i)^2` is strictly supermodular on every coordinate box `box a b`. -/
theorem isStrictlySupermodularOn_sq_sum {d : ℕ} (a b : Fin d → ℝ) :
    IsStrictlySupermodularOn a b (fun x : Fin d → ℝ ↦ (∑ i, x i) ^ 2) := by
  rw [isStrictlySupermodularOn_iff, isC2OnBox_iff]
  refine ⟨fun x _ ↦ (ContDiff.sum fun i _ ↦
    contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).pow 2 |>.contDiffAt, fun i j hij x _ ↦ ?_⟩
  let p := fun k : Fin d ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ∑ k : Fin d, p k
  have hL : (fun y : Fin d → ℝ ↦ ∑ k, y k) = L := funext fun y ↦ by simp [L, p]
  have hfd1 : ∀ z, partialDeriv j (fun y : Fin d → ℝ ↦ (∑ k, y k) ^ 2) z = 2 * L z := fun z ↦ by
    have heq : (fun y : Fin d → ℝ ↦ (∑ k, y k) ^ 2) = fun y ↦ L y ^ 2 := by
      ext y; simp [L, p]
    have hfd := (L.hasFDerivAt (x := z)).pow 2
    rw [partialDeriv_apply, heq, hfd.fderiv]
    simp [L, p]
  rw [mixedPartial_apply, funext hfd1, (L.hasFDerivAt (x := x).const_mul 2).fderiv]
  simp [L, p]

/-- **Example 25 (strict coordinate monotonicity when `0 ≤ ∑ i, a i`)**: when the box minimum sum
satisfies `0 ≤ ∑ i, a i`, `x ↦ (∑ i, x i)^2` is strictly coordinatewise increasing on `box a b`. -/
theorem isCoordStrictMonoWrt_sq_sum {d : ℕ} {a b : Fin d → ℝ} (ha : 0 ≤ ∑ i : Fin d, a i) :
    IsCoordStrictMonoWrt a b Set.univ (fun x : Fin d → ℝ ↦ (∑ i, x i) ^ 2) := by
  rw [isCoordStrictMonoWrt_iff]
  intro i
  refine ⟨fun _ x hx y hy hother hlt ↦ ?_, fun hni ↦ absurd (Set.mem_univ i) hni⟩
  have hsum_nn : 0 ≤ ∑ k : Fin d, x k :=
    ha.trans (Finset.sum_le_sum fun k _ ↦ (mem_box_iff.mp hx k).1)
  have heq_erase : ∑ k ∈ Finset.univ.erase i, x k = ∑ k ∈ Finset.univ.erase i, y k :=
    Finset.sum_congr rfl fun k hk ↦ hother k (Finset.ne_of_mem_erase hk)
  have hsum_lt : ∑ k : Fin d, x k < ∑ k : Fin d, y k := by
    have hx' := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    have hy' := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
    linarith
  nlinarith

/-- **Example 25 (variance-equivalence identity)**: for any coupling `γ` of square-integrable
marginals `μ j`, `∫ x, negSqDiffSum x ∂γ` equals the variance `Var_γ(∑ x_i)` shifted by the
marginal-only quantity `(∑ i, ∫ t, t ∂(μ i))^2 - d * ∑ i, ∫ t, t^2 ∂(μ i)`. -/
theorem integral_negSqDiffSum_eq_variance_sub {d : ℕ} {μ : Fin d → Measure ℝ}
    (hμ2 : ∀ j, Integrable (fun t : ℝ ↦ t ^ 2) (μ j))
    {γ : Measure (Fin d → ℝ)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    ∫ x, negSqDiffSum x ∂γ =
      (∫ x, (∑ i, x i) ^ 2 ∂γ - (∑ i, ∫ t, t ∂(μ i)) ^ 2) +
        (∑ i, ∫ t, t ∂(μ i)) ^ 2 - (d : ℝ) * ∑ i, ∫ t, t ^ 2 ∂(μ i) := by
  have hsq_int : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i ^ 2) γ := fun i ↦
    ((⟨measurable_pi_apply i, hγ.marginal_eq i⟩ :
      MeasurePreserving (Function.eval i) γ (μ i)).integrable_comp_of_integrable (hμ2 i))
  have hsum_sq_int : Integrable (fun x : Fin d → ℝ ↦ (∑ i, x i) ^ 2) γ := by
    have hmem2 : ∀ i : Fin d, MemLp (fun x : Fin d → ℝ ↦ x i) 2 γ := fun i ↦
      hγ.memLp_comp_eval i ((memLp_two_iff_integrable_sq
        (aestronglyMeasurable_id : AEStronglyMeasurable id (μ i))).mpr (hμ2 i))
    exact (memLp_two_iff_integrable_sq
      ((measurable_sum_real d).aestronglyMeasurable)).mp (memLp_finsetSum Finset.univ fun i _ ↦
        hmem2 i)
  have hsum_indiv_int : Integrable (fun x : Fin d → ℝ ↦ (d : ℝ) * ∑ i, x i ^ 2) γ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hsq_int i).const_mul (d : ℝ)
  have heq : negSqDiffSum =
      fun x : Fin d → ℝ ↦ (∑ i, x i) ^ 2 - (d : ℝ) * ∑ i, x i ^ 2 :=
    funext negSqDiffSum_eq_sumSq_sub
  rw [heq, integral_sub hsum_sq_int hsum_indiv_int, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hsq_int i]
  have hmarg_sq (i : Fin d) : ∫ x, x i ^ 2 ∂γ = ∫ t, t ^ 2 ∂(μ i) :=
    hγ.integral_comp_eval i (hμ2 i).aestronglyMeasurable
  simp_rw [hmarg_sq]; ring

/-- **Example 25 ($C^2$ convex sums are supermodular)**: whenever `H : ℝ → ℝ` is `C^2` and convex
on `ℝ`, `x ↦ H (∑ i, x i)` is supermodular on every box `box a b`. -/
theorem isSupermodularOn_comp_sum {d : ℕ} (a b : Fin d → ℝ) {H : ℝ → ℝ}
    (hH_c2 : ContDiff ℝ 2 H) (hH_conv : ConvexOn ℝ Set.univ H) :
    IsSupermodularOn a b (fun x : Fin d → ℝ ↦ H (∑ i, x i)) := by
  rw [isSupermodularOn_iff, isC2OnBox_iff]
  refine ⟨fun x _ ↦ (hH_c2.comp (ContDiff.sum fun i _ ↦
    contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)).contDiffAt, fun i j _ x _ ↦ ?_⟩
  let p := fun k : Fin d ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ∑ k : Fin d, p k
  have hL : (fun y : Fin d → ℝ ↦ ∑ k, y k) = L := funext fun y ↦ by simp [L, p]
  have hpd : partialDeriv j (fun y : Fin d → ℝ ↦ H (∑ k, y k)) =
      fun z ↦ deriv H (∑ k, z k) := funext fun z ↦ by
    have hL_fd : HasFDerivAt (fun y : Fin d → ℝ ↦ ∑ k, y k) L z := by
      rw [hL]; exact L.hasFDerivAt
    have hf := (hH_c2.differentiable (by norm_num) (∑ k, z k)).hasDerivAt.comp_hasFDerivAt z
      hL_fd
    change HasFDerivAt (fun y : Fin d → ℝ ↦ H (∑ k, y k)) _ z at hf
    rw [partialDeriv_apply, hf.fderiv]
    simp [L, p]
  have hd2_deriv : Differentiable ℝ (deriv H) :=
    hH_c2.deriv'.differentiable one_ne_zero
  have hd2_full : HasFDerivAt (fun z : Fin d → ℝ ↦ deriv H (∑ k, z k))
      ((deriv (deriv H) (∑ k, x k)) • L) x := by
    have hL_fd : HasFDerivAt (fun z : Fin d → ℝ ↦ ∑ k, z k) L x := by
      rw [hL]; exact L.hasFDerivAt
    exact (hd2_deriv (∑ k, x k)).hasDerivAt.comp_hasFDerivAt x hL_fd
  rw [mixedPartial_apply, hpd, hd2_full.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul, mul_one, L, p]
  have hmono : Monotone (deriv H) := fun u v huv ↦
    hH_conv.monotoneOn_deriv (fun z _ ↦ hH_c2.differentiable (by norm_num) z)
      (Set.mem_univ u) (Set.mem_univ v) huv
  have htend := hasDerivAt_iff_tendsto_slope.mp (hd2_deriv (∑ k, x k)).hasDerivAt
  refine ge_of_tendsto (htend.mono_left (nhdsGT_le_nhdsNE _)) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one (∑ k, x k))] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono ht.1.le)) (sub_pos.mpr ht.1).le

private lemma continuous_of_convexOn_univ {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) :
    Continuous H :=
  continuousOn_univ.mp (hH.continuousOn isOpen_univ)

private lemma expectedShortfall_le_of_isIncreasingConvexOrder {η₁ η₂ : Measure ℝ}
    (h : ProbabilityTheory.IsIncreasingConvexOrder η₁ η₂) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.expectedShortfall η₁ β ≤ ProbabilityTheory.expectedShortfall η₂ β := by
  have _ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have _ := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have h1 : Integrable id η₁ := h.hasFiniteFirstMoment_left.integrable_id
  have h2 : Integrable id η₂ := h.hasFiniteFirstMoment_right.integrable_id
  let t : ℝ := ProbabilityTheory.valueAtRisk η₂ β
  have hle_ru := ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj h1 hβ t
  have heq_ru := ProbabilityTheory.rockafellarUryasevObj_valueAtRisk h2 hβ
  rw [ProbabilityTheory.rockafellarUryasevObj_apply] at hle_ru heq_ru
  have hg_mono : Monotone (fun x : ℝ ↦ max (x - t) 0) :=
    fun x y hxy ↦ max_le_max_right 0 (sub_le_sub_right hxy t)
  have hg_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (x - t) 0) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ max_le ?_ (add_nonneg ?_ ?_)⟩
    · have hx : x - t ≤ max (x - t) 0 := le_max_left _ _
      have hy : y - t ≤ max (y - t) 0 := le_max_left _ _
      simp only [smul_eq_mul]
      calc a * x + b * y - t = a * x + b * y - (a + b) * t := by rw [hab, one_mul]
        _ = a * (x - t) + b * (y - t) := by ring
        _ ≤ a * max (x - t) 0 + b * max (y - t) 0 :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    · exact mul_nonneg ha (le_max_right _ _)
    · exact mul_nonneg hb (le_max_right _ _)
  have hg_int (η : Measure ℝ) [IsProbabilityMeasure η] (hη : Integrable id η) :
      Integrable (fun x : ℝ ↦ max (x - t) 0) η := by
    have hcont : Continuous (fun x : ℝ ↦ max (x - t) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    refine (hη.norm.add (integrable_const |t|)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (x - t) 0), max_le_iff]
    simp only [Pi.add_apply, id_eq, Real.norm_eq_abs]
    exact ⟨(sub_le_sub_right (le_abs_self x) t).trans (by linarith [neg_abs_le t]),
      add_nonneg (abs_nonneg x) (abs_nonneg t)⟩
  have hint_le := h.integral_le hg_mono hg_conv (hg_int η₁ h1) (hg_int η₂ h2)
  have hden : 0 ≤ (1 - β)⁻¹ := inv_nonneg.mpr (by linarith [hβ.2])
  have hmul := mul_le_mul_of_nonneg_left hint_le hden
  linarith

private lemma integral_quantile_eq_integral_id (η : Measure ℝ) [IsProbabilityMeasure η] :
    ∫ m in Set.Ioo (0 : ℝ) 1, η.quantile m = ∫ x, x ∂η := by
  have h := ProbabilityTheory.spectralRiskMeasure_const_one η
  rwa [ProbabilityTheory.spectralRiskMeasure_apply,
    show (fun t ↦ (1 : ℝ) * η.quantile t) = η.quantile from funext fun _ ↦ one_mul _] at h

private lemma spectralRiskMeasure_le_of_isIncreasingConvexOrder {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {η₁ η₂ : Measure ℝ}
    (h : ProbabilityTheory.IsIncreasingConvexOrder η₁ η₂) :
    ProbabilityTheory.spectralRiskMeasure α η₁ ≤
      ProbabilityTheory.spectralRiskMeasure α η₂ := by
  have ⟨hα_nn, hα_mono⟩ := isBoundedSpectralFunction_iff.mp hα
  have _ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have _ := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have h1 : Integrable id η₁ := h.hasFiniteFirstMoment_left.integrable_id
  have h2 : Integrable id η₂ := h.hasFiniteFirstMoment_right.integrable_id
  let α₀ : ℝ := α 0
  let α₁ : ℝ := α 1
  have hα0_nn : 0 ≤ α₀ := hα_nn 0 ⟨le_rfl, zero_le_one⟩
  have hα01 : α₀ ≤ α₁ := hα_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  let αt : ℝ → ℝ := fun m ↦ if m ≤ 0 then α₀ else if m ≤ 1 then α m else α₁
  have hαt_mono : Monotone αt := fun u v huv ↦ by
    dsimp [αt]
    split_ifs
    · exact le_rfl
    · exact hα_mono ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by assumption⟩ (by linarith)
    · exact hα01
    · linarith
    · exact hα_mono ⟨by linarith, by assumption⟩ ⟨by linarith, by assumption⟩ huv
    · exact hα_mono ⟨by linarith, by assumption⟩ ⟨zero_le_one, le_rfl⟩ (by assumption)
    · linarith
    · linarith
    · exact le_rfl
  have hαt_meas : Measurable αt := hαt_mono.measurable
  have hαt_eq : ∀ m ∈ Set.Ioo (0 : ℝ) 1, αt m = α m := fun m hm ↦ by
    dsimp [αt]
    rw [ite_eq_right (not_le.mpr hm.1), ite_eq_left hm.2.le]
  let μm : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μy : Measure ℝ := volume.restrict (Set.Ioo α₀ α₁)
  have _ : IsProbabilityMeasure μm := ⟨by simp [μm]⟩
  have _ : IsFiniteMeasure μy := ⟨by simp [μy]⟩
  let S_y (y : ℝ) : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | y < α t}
  let β (y : ℝ) : ℝ := by
    classical
    exact if (S_y y).Nonempty then sInf (S_y y) else 1
  have hβ_mem (y : ℝ) : β y ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    dsimp [β]
    split_ifs with hne
    · have ⟨t₀, ht₀⟩ := hne
      have hbdd : BddBelow (S_y y) := ⟨0, fun t ht ↦ ht.1.1.le⟩
      exact ⟨le_csInf hne fun t ht ↦ ht.1.1.le, (csInf_le hbdd ht₀).trans ht₀.1.2.le⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hβ_iff (y : ℝ) {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hne : m ≠ β y) :
      y < αt m ↔ β y < m := by
    classical
    rw [hαt_eq m hm]
    constructor
    · intro hy
      have hmem : m ∈ S_y y := ⟨hm, hy⟩
      have hne_s : (S_y y).Nonempty := ⟨m, hmem⟩
      have hbdd : BddBelow (S_y y) := ⟨0, fun t ht ↦ ht.1.1.le⟩
      have hle : β y ≤ m := by
        dsimp [β]; rw [ite_eq_left hne_s]; exact csInf_le hbdd hmem
      exact lt_of_le_of_ne hle hne.symm
    · intro hbm
      have hne_s : (S_y y).Nonempty := by
        by_contra hempty
        have hb1 : β y = 1 := by dsimp [β]; rw [ite_eq_right hempty]
        linarith [hm.2]
      have hinf_lt : sInf (S_y y) < m := by
        dsimp [β] at hbm; rwa [ite_eq_left hne_s] at hbm
      obtain ⟨t, ht, htm⟩ := exists_lt_of_csInf_lt hne_s hinf_lt
      exact lt_of_lt_of_le ht.2
        (hα_mono (Set.Ioo_subset_Icc_self ht.1) (Set.Ioo_subset_Icc_self hm) htm.le)
  have hrepr : ∀ (η : Measure ℝ) [IsProbabilityMeasure η], Integrable id η →
      let G : ℝ × ℝ → ℝ := fun p ↦ if p.2 < αt p.1 then η.quantile p.1 else 0
      Integrable (fun y ↦ ∫ m in Set.Ioo (β y) 1, η.quantile m) μy ∧
        ProbabilityTheory.spectralRiskMeasure α η - α₀ * ∫ x, x ∂η =
          ∫ y, (∫ m in Set.Ioo (β y) 1, η.quantile m) ∂μy := by
    intro η _ hη G
    have hq_int : Integrable η.quantile μm :=
      (Measure.measurePreserving_quantile η).integrable_comp_of_integrable hη
    have hG_meas : Measurable G :=
      (Measure.measurable_quantile η |>.comp measurable_fst).ite
        (measurableSet_lt measurable_snd (hαt_meas.comp measurable_fst)) measurable_const
    have hG_int : Integrable G (μm.prod μy) := by
      refine (hq_int.norm.comp_fst μy).mono' hG_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      dsimp [G]
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    have h_inner_m : ∀ m ∈ Set.Ioo (0 : ℝ) 1,
        ∫ y, G (m, y) ∂μy = (α m - α₀) * η.quantile m := fun m hm ↦ by
      have hα_le : α₀ ≤ α m := (hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm)).1
      have hα_le1 : α m ≤ α₁ := (hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm)).2
      have hfun : (fun y ↦ G (m, y)) =
          (Set.Iio (α m)).indicator (fun _ ↦ η.quantile m) := funext fun y ↦ by
        dsimp [G]
        simp only [hαt_eq m hm, Set.indicator_apply, Set.mem_Iio]
      have hinter : Set.Ioo α₀ α₁ ∩ Set.Iio (α m) = Set.Ioo α₀ (α m) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
        exact ⟨fun ⟨⟨hlo, _⟩, hhi⟩ ↦ ⟨hlo, hhi⟩,
          fun ⟨hlo, hhi⟩ ↦ ⟨⟨hlo, hhi.trans_le hα_le1⟩, hhi⟩⟩
      rw [hfun, setIntegral_indicator measurableSet_Iio, hinter, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hα_le)]
    have hα_mul_int : Integrable (fun m ↦ α m * η.quantile m) μm := by
      have hasm : AEStronglyMeasurable (fun m ↦ α m * η.quantile m) μm :=
        (hα.aemeasurable_restrict_Ioo.mul
          (Measure.measurable_quantile η).aemeasurable).aestronglyMeasurable
      refine (hq_int.norm.const_mul α₁).mono' hasm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
      have hm_icc := Set.Ioo_subset_Icc_self hm
      have hbd := hα.mem_Icc_of_mem_Icc hm_icc
      have hnn : 0 ≤ α m := hα_nn m hm_icc
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul hbd.2 le_rfl (abs_nonneg _) (hα0_nn.trans hα01)
    have hα₀_mul_int : Integrable (fun m ↦ α₀ * η.quantile m) μm := hq_int.const_mul α₀
    have hway1 : ∫ p, G p ∂(μm.prod μy) =
        ProbabilityTheory.spectralRiskMeasure α η - α₀ * ∫ x, x ∂η := by
      rw [integral_prod G hG_int]
      have hae : (fun m ↦ ∫ y, G (m, y) ∂μy) =ᵐ[μm]
          fun m ↦ α m * η.quantile m - α₀ * η.quantile m := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
        rw [h_inner_m m hm, sub_mul]
      rw [integral_congr_ae hae, integral_sub hα_mul_int hα₀_mul_int, integral_const_mul,
        ← ProbabilityTheory.spectralRiskMeasure_apply, integral_quantile_eq_integral_id η]
    have h_inner_y (y : ℝ) : ∫ m, G (m, y) ∂μm = ∫ m in Set.Ioo (β y) 1, η.quantile m := by
      have hne_β : ({β y} : Set ℝ)ᶜ ∈ ae volume := by
        simp only [mem_ae_iff, compl_compl, measure_singleton]
      have hae : (fun m ↦ G (m, y)) =ᵐ[μm] (Set.Ioo (β y) 1).indicator η.quantile := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_mono Measure.restrict_le_self hne_β] with m hm hm_ne
        have hm_ne' : m ≠ β y := fun heq ↦ hm_ne (by simp [heq])
        dsimp [G]
        simp only [Set.indicator_apply, Set.mem_Ioo]
        by_cases hcond : y < αt m
        · have hbm := (hβ_iff y hm hm_ne').mp hcond
          simp only [hcond, ↓reduceIte, hbm, hm.2, and_self]
        · have hnbm : ¬ (β y < m) := fun hbm ↦ hcond ((hβ_iff y hm hm_ne').mpr hbm)
          simp only [hcond, ↓reduceIte, hnbm, false_and]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (β y) 1 = Set.Ioo (β y) 1 := by
        ext m; simp only [Set.mem_inter_iff, Set.mem_Ioo]
        exact ⟨fun ⟨_, h2'⟩ ↦ h2', fun ⟨h1', h2'⟩ ↦ ⟨⟨(hβ_mem y).1.trans_lt h1', h2'⟩, h1', h2'⟩⟩
      rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo, hinter]
    have hint_y : Integrable (fun y ↦ ∫ m in Set.Ioo (β y) 1, η.quantile m) μy := by
      simpa only [← h_inner_y] using hG_int.integral_prod_right
    have hway2 : ∫ p, G p ∂(μm.prod μy) =
        ∫ y, (∫ m in Set.Ioo (β y) 1, η.quantile m) ∂μy := by
      rw [integral_prod_symm G hG_int]
      exact integral_congr_ae (ae_of_all μy h_inner_y)
    exact ⟨hint_y, hway1.symm.trans hway2⟩
  obtain ⟨hint1, heq1⟩ := hrepr η₁ h1
  obtain ⟨hint2, heq2⟩ := hrepr η₂ h2
  have hpoint : ∀ y : ℝ,
      (∫ m in Set.Ioo (β y) 1, η₁.quantile m) ≤ ∫ m in Set.Ioo (β y) 1, η₂.quantile m := by
    intro y
    rcases eq_or_lt_of_le (hβ_mem y).1 with hb0 | hb0_lt
    · rw [← hb0, integral_quantile_eq_integral_id η₁, integral_quantile_eq_integral_id η₂]
      exact h.integral_id_le
    · rcases eq_or_lt_of_le (hβ_mem y).2 with hb1 | hb1_lt
      · simp only [hb1, Set.Ioo_self, Measure.restrict_empty, integral_zero_measure, le_rfl]
      · have hβ_ioo : β y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb0_lt, hb1_lt⟩
        have hpos : 0 < 1 - β y := sub_pos.mpr hb1_lt
        have he1 : ∫ m in Set.Ioo (β y) 1, η₁.quantile m =
            (1 - β y) * ProbabilityTheory.expectedShortfall η₁ (β y) := by
          rw [ProbabilityTheory.expectedShortfall_apply, mul_inv_cancel_left₀ hpos.ne']
        have he2 : ∫ m in Set.Ioo (β y) 1, η₂.quantile m =
            (1 - β y) * ProbabilityTheory.expectedShortfall η₂ (β y) := by
          rw [ProbabilityTheory.expectedShortfall_apply, mul_inv_cancel_left₀ hpos.ne']
        rw [he1, he2]
        exact mul_le_mul_of_nonneg_left
          (expectedShortfall_le_of_isIncreasingConvexOrder h hβ_ioo) hpos.le
  have hy_le : (∫ y, (∫ m in Set.Ioo (β y) 1, η₁.quantile m) ∂μy) ≤
      ∫ y, (∫ m in Set.Ioo (β y) 1, η₂.quantile m) ∂μy :=
    integral_mono hint1 hint2 hpoint
  have hmean_le : α₀ * ∫ x, x ∂η₁ ≤ α₀ * ∫ x, x ∂η₂ :=
    mul_le_mul_of_nonneg_left h.integral_id_le hα0_nn
  linarith [heq1, heq2, hy_le, hmean_le]

private lemma isIncreasingConvexOrder_map_of_convexOrder {η₁ η₂ : Measure ℝ}
    (hcx : ProbabilityTheory.ConvexOrder η₁ η₂) {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H)
    (h1 : Integrable H η₁) (h2 : Integrable H η₂) :
    ProbabilityTheory.IsIncreasingConvexOrder (η₁.map H) (η₂.map H) := by
  have _ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have _ := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hH_cont : Continuous H := continuous_of_convexOn_univ hH
  have hH_meas : Measurable H := hH_cont.measurable
  rw [ProbabilityTheory.isIncreasingConvexOrder_iff]
  refine ⟨ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance,
      (integrable_map_measure aestronglyMeasurable_id hH_meas.aemeasurable).mpr h1⟩,
    ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance,
      (integrable_map_measure aestronglyMeasurable_id hH_meas.aemeasurable).mpr h2⟩,
    fun f hf_mono hf_conv hf1 hf2 ↦ ?_⟩
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf_conv
  have hcomp_cont : Continuous (f ∘ H) := hf_cont.comp hH_cont
  have hcomp_conv : ConvexOn ℝ Set.univ (f ∘ H) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    exact (hf_mono (hH.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)).trans
      (hf_conv.2 (Set.mem_univ (H x)) (Set.mem_univ (H y)) ha hb hab)
  have hf1_comp : Integrable (f ∘ H) η₁ :=
    (integrable_map_measure hf_cont.aestronglyMeasurable hH_meas.aemeasurable).mp hf1
  have hf2_comp : Integrable (f ∘ H) η₂ :=
    (integrable_map_measure hf_cont.aestronglyMeasurable hH_meas.aemeasurable).mp hf2
  rw [integral_map hH_meas.aemeasurable hf_cont.aestronglyMeasurable,
    integral_map hH_meas.aemeasurable hf_cont.aestronglyMeasurable]
  exact hcx.integral_le hcomp_conv hcomp_cont hf1_comp hf2_comp

private lemma comonotoneSumMeasure_univ_eq_map_sum {d : ℕ} (μ : Fin d → Measure ℝ) :
    ProbabilityTheory.comonotoneSumMeasure Finset.univ μ =
      (sComonotoneCoupling Set.univ μ).map (fun x : Fin d → ℝ ↦ ∑ j, x j) := by
  have hmp_sub : MeasurePreserving (fun u : ℝ ↦ (1 : ℝ) - u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hpre : (fun u : ℝ ↦ (1 : ℝ) - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    simpa only [hpre] using
      (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage_emb
        (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding (Set.Ioo (0 : ℝ) 1)
  have hsum_q_m : Measurable (fun t : ℝ ↦ ∑ j : Fin d, (μ j).quantile t) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ Measure.measurable_quantile (μ j)
  have hsub_m : Measurable (fun u : ℝ ↦ (1 : ℝ) - u) := measurable_const.sub measurable_id
  have hG_m : Measurable (fun t (j : Fin d) ↦ comonotoneCoord Set.univ μ j t) :=
    Measurable.of_eval fun j ↦ measurable_comonotoneCoord Set.univ μ j
  rw [ProbabilityTheory.comonotoneSumMeasure_def, sComonotoneCoupling_def,
    Measure.map_map (measurable_sum_real d) hG_m]
  have hcom_fun : ProbabilityTheory.comonotoneSum Finset.univ μ =
      (fun t : ℝ ↦ ∑ j : Fin d, (μ j).quantile t) ∘ fun u : ℝ ↦ (1 : ℝ) - u := by
    ext u
    rw [ProbabilityTheory.comonotoneSum_apply]
    simp only [Function.comp_apply, ProbabilityTheory.survivalQuantile_apply]
  rw [hcom_fun, ← Measure.map_map hsum_q_m hsub_m, hmp_sub.map_eq]
  congr 1; ext t; simp

/-- **Example 25 (general convex-sum inequality for arbitrary couplings)**: for `d ≥ 1`, any bounded
spectral function `α`, any convex function `H : ℝ → ℝ` (with no smoothness or monotonicity
assumptions), integrable marginals `μ j`, and any coupling `γ` of `μ` for which `H (∑ i, x i)` is
integrable under both `γ` and `sComonotoneCoupling Set.univ μ`,
`spectralRiskMeasure α (γ.map (H ∘ sum)) ≤`
`spectralRiskMeasure α ((sComonotoneCoupling Set.univ μ).map (H ∘ sum))`. -/
theorem spectralRiskMeasure_map_comp_sum_le {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hμ_int : ∀ j, Integrable id (μ j))
    {γ : Measure (Fin d → ℝ)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hγ_int : Integrable (fun x : Fin d → ℝ ↦ H (∑ i, x i)) γ)
    (hcom_int : Integrable (fun x : Fin d → ℝ ↦ H (∑ i, x i))
      (sComonotoneCoupling Set.univ μ)) :
    ProbabilityTheory.spectralRiskMeasure α (γ.map (fun x : Fin d → ℝ ↦ H (∑ i, x i))) ≤
      ProbabilityTheory.spectralRiskMeasure α
        ((sComonotoneCoupling Set.univ μ).map (fun x : Fin d → ℝ ↦ H (∑ i, x i))) := by
  let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  let sumFn : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i, x i
  have hsum_m : Measurable sumFn := measurable_sum_real d
  have hH_cont : Continuous H := continuous_of_convexOn_univ hH
  have hH_meas : Measurable H := hH_cont.measurable
  have hcx_raw := ProbabilityTheory.convexOrder_map_sum_comonotoneSumMeasure (P := γ)
    (s := Finset.univ) (Y := fun j x ↦ x j)
    (fun j _ ↦ measurable_pi_apply j)
    (fun j _ ↦ (⟨measurable_pi_apply j, hγ.marginal_eq j⟩ :
      MeasurePreserving (Function.eval j) γ (μ j)).integrable_comp_of_integrable (hμ_int j))
  have hmarg_eq : (fun j : Fin d ↦ γ.map (fun x : Fin d → ℝ ↦ x j)) = μ :=
    funext fun j ↦ hγ.marginal_eq j
  rw [hmarg_eq, comonotoneSumMeasure_univ_eq_map_sum μ] at hcx_raw
  have h1 : Integrable H (γ.map sumFn) :=
    (integrable_map_measure hH_cont.aestronglyMeasurable hsum_m.aemeasurable).mpr hγ_int
  have h2 : Integrable H ((sComonotoneCoupling Set.univ μ).map sumFn) :=
    (integrable_map_measure hH_cont.aestronglyMeasurable hsum_m.aemeasurable).mpr hcom_int
  have hicx := isIncreasingConvexOrder_map_of_convexOrder hcx_raw hH h1 h2
  have hle := spectralRiskMeasure_le_of_isIncreasingConvexOrder hα hicx
  rwa [Measure.map_map hH_meas hsum_m, Measure.map_map hH_meas hsum_m] at hle

/-- **Example 25 (optimality for arbitrary convex functions of the sum)**: for `d ≥ 1`, any bounded
spectral function `α`, any convex function `H : ℝ → ℝ` (without `C^2` or monotonicity assumptions),
and compactly supported probability marginals `μ j` on `[a j, b j]`,
`sComonotoneCoupling Set.univ μ` maximizes `maxSpectralRisk α (fun x ↦ H (∑ i, x i)) μ`. -/
theorem isOptimalRiskCoupling_comp_sum {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {H : ℝ → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    IsOptimalRiskCoupling α (fun x : Fin d → ℝ ↦ H (∑ i, x i)) μ
        (sComonotoneCoupling Set.univ μ) ∧
      maxSpectralRisk α (fun x : Fin d → ℝ ↦ H (∑ i, x i)) μ =
        ProbabilityTheory.spectralRiskMeasure α
          ((sComonotoneCoupling Set.univ μ).map (fun x : Fin d → ℝ ↦ H (∑ i, x i))) := by
  have hH_cont : Continuous H := continuous_of_convexOn_univ hH_conv
  let f : (Fin d → ℝ) → ℝ := fun x ↦ H (∑ i, x i)
  have hf_cont : Continuous f :=
    hH_cont.comp (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
  have hμ_int : ∀ j, Integrable id (μ j) := fun j ↦ integrable_id_of_Icc_ex (hsupp j)
  have hcom_coup := isMultiCoupling_sComonotoneCoupling Set.univ μ
  have hcom_int : Integrable f (sComonotoneCoupling Set.univ μ) :=
    integrable_of_continuous_box_ex hf_cont hsupp hcom_coup
  have hopt : IsOptimalRiskCoupling α f μ (sComonotoneCoupling Set.univ μ) := by
    refine isOptimalRiskCoupling_iff.mpr ⟨hcom_coup, hcom_int, fun γ hγ hγ_int ↦ ?_⟩
    exact spectralRiskMeasure_map_comp_sum_le hα hH_conv hμ_int hγ hγ_int hcom_int
  have hmax : maxSpectralRisk α f μ =
      ProbabilityTheory.spectralRiskMeasure α ((sComonotoneCoupling Set.univ μ).map f) := by
    obtain ⟨hc, hint, hle⟩ := isOptimalRiskCoupling_iff.mp hopt
    rw [maxSpectralRisk_apply]
    exact IsGreatest.csSup_eq ⟨⟨_, ⟨hc, hint⟩, rfl⟩,
      fun _ ⟨γ', ⟨hγ', hf'⟩, heq⟩ ↦ heq ▸ hle γ' hγ' hf'⟩
  exact ⟨hopt, hmax⟩

/-- **Example 25 (explicit quantile-integral formula under box-range monotonicity)**: when `H` is
convex on `ℝ` and nondecreasing on the sum range `Set.Icc (∑ i, a i) (∑ i, b i)`,
`maxSpectralRisk α (fun x ↦ H (∑ i, x i)) μ` equals
`∫ m in Set.Ioo 0 1, α m * H (∑ j, (μ j).quantile m)`. -/
theorem maxSpectralRisk_comp_sum_eq_integral {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {H : ℝ → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_mono : MonotoneOn H (Set.Icc (∑ i : Fin d, a i) (∑ i : Fin d, b i)))
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    maxSpectralRisk α (fun x : Fin d → ℝ ↦ H (∑ i, x i)) μ =
      ∫ m in Set.Ioo (0 : ℝ) 1, α m * H (∑ j : Fin d, (μ j).quantile m) := by
  have hH_cont : Continuous H := continuous_of_convexOn_univ hH_conv
  let f : (Fin d → ℝ) → ℝ := fun x ↦ H (∑ i, x i)
  have hf_meas : Measurable f :=
    (hH_cont.comp (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)).measurable
  rw [(isOptimalRiskCoupling_comp_sum hα hH_conv hsupp).2,
    ProbabilityTheory.spectralRiskMeasure_apply]
  let g_q : ℝ → ℝ := fun m ↦ H (∑ j : Fin d, (μ j).quantile m)
  have hq_mem : ∀ j : Fin d, ∀ m ∈ Set.Ioo (0 : ℝ) 1, (μ j).quantile m ∈ Set.Icc (a j) (b j) :=
    fun j m hm ↦ Set.ordConnected_Icc.quantile_mem
      (ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (hsupp j))) hm.1 hm.2
  have hg_mono : MonotoneOn g_q (Set.Ioo (0 : ℝ) 1) := fun m₁ hm₁ m₂ hm₂ hle ↦ by
    refine hH_mono
      ⟨Finset.sum_le_sum fun j _ ↦ (hq_mem j m₁ hm₁).1,
        Finset.sum_le_sum fun j _ ↦ (hq_mem j m₁ hm₁).2⟩
      ⟨Finset.sum_le_sum fun j _ ↦ (hq_mem j m₂ hm₂).1,
        Finset.sum_le_sum fun j _ ↦ (hq_mem j m₂ hm₂).2⟩
      (Finset.sum_le_sum fun j _ ↦ (μ j).monotoneOn_quantile hm₁ hm₂ hle)
  have hmap_eq : (sComonotoneCoupling Set.univ μ).map f =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map g_q := by
    have hG_m : Measurable (fun m (j : Fin d) ↦ comonotoneCoord Set.univ μ j m) :=
      Measurable.of_eval fun j ↦ measurable_comonotoneCoord Set.univ μ j
    rw [sComonotoneCoupling_def, Measure.map_map hf_meas hG_m]
    congr 1; ext m; simp [f, g_q]
  have hq_g := hmap_eq ▸ Measure.quantile_map_volume_Ioo_ae hg_mono
  refine integral_congr_ae ?_
  filter_upwards [hq_g] with m hm
  rw [hm]

/-- **Example 25 (unconditional optimality for `(∑ i, x i)^2`)**: for `d ≥ 1`, any bounded
spectral function `α`, and any compactly supported probability marginals `μ j` on `[a j, b j]`
(even when losses are signed), `sComonotoneCoupling Set.univ μ` maximizes
`maxSpectralRisk α (fun x ↦ (∑ i, x i)^2) μ`. -/
theorem isOptimalRiskCoupling_sq_sum {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    IsOptimalRiskCoupling α (fun x : Fin d → ℝ ↦ (∑ i, x i) ^ 2) μ
        (sComonotoneCoupling Set.univ μ) ∧
      maxSpectralRisk α (fun x : Fin d → ℝ ↦ (∑ i, x i) ^ 2) μ =
        ProbabilityTheory.spectralRiskMeasure α
          ((sComonotoneCoupling Set.univ μ).map (fun x : Fin d → ℝ ↦ (∑ i, x i) ^ 2)) :=
  isOptimalRiskCoupling_comp_sum hα (even_two.convexOn_pow) hsupp

/-- **Example 25 (explicit value for `(∑ i, x i)^2` when `0 ≤ ∑ i, a i`)**: under the sharp
condition `0 ≤ ∑ i, a i`, `maxSpectralRisk α (fun x ↦ (∑ i, x i)^2) μ` equals the quantile
integral `∫ m in Set.Ioo 0 1, α m * (∑ j, (μ j).quantile m)^2`. -/
theorem maxSpectralRisk_sq_sum_eq_integral {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} (ha : 0 ≤ ∑ i : Fin d, a i)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    maxSpectralRisk α (fun x : Fin d → ℝ ↦ (∑ i, x i) ^ 2) μ =
      ∫ m in Set.Ioo (0 : ℝ) 1, α m * (∑ j : Fin d, (μ j).quantile m) ^ 2 := by
  have hmono : MonotoneOn (fun z : ℝ ↦ z ^ 2)
      (Set.Icc (∑ i : Fin d, a i) (∑ i : Fin d, b i)) :=
    fun u hu _ _ huv ↦ by
      dsimp only; rw [sq, sq]
      exact mul_self_le_mul_self (ha.trans hu.1) huv
  exact maxSpectralRisk_comp_sum_eq_integral hα (even_two.convexOn_pow) hmono hsupp

/-- **Example 25 (basket call option `x ↦ max ((∑ i, x i) - K) 0`)**: since `z ↦ max (z - K) 0` is
convex and globally nondecreasing on `ℝ`, `sComonotoneCoupling Set.univ μ` optimizes
`maxSpectralRisk α (fun x ↦ max ((∑ i, x i) - K) 0) μ` with the explicit quantile-integral value
for every strike `K : ℝ` and arbitrary compact box `[a j, b j]`. -/
theorem isOptimalRiskCoupling_basketCallOption {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} (K : ℝ) {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    IsOptimalRiskCoupling α (fun x : Fin d → ℝ ↦ max ((∑ i, x i) - K) 0) μ
        (sComonotoneCoupling Set.univ μ) ∧
      maxSpectralRisk α (fun x : Fin d → ℝ ↦ max ((∑ i, x i) - K) 0) μ =
        ∫ m in Set.Ioo (0 : ℝ) 1, α m * max ((∑ j : Fin d, (μ j).quantile m) - K) 0 := by
  let H : ℝ → ℝ := fun z ↦ max (z - K) 0
  have hH_conv : ConvexOn ℝ Set.univ H := by
    refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ max_le ?_ (add_nonneg ?_ ?_)⟩
    · have hx : x - K ≤ max (x - K) 0 := le_max_left _ _
      have hy : y - K ≤ max (y - K) 0 := le_max_left _ _
      simp only [H, smul_eq_mul]
      calc c * x + d * y - K = c * x + d * y - (c + d) * K := by rw [hcd, one_mul]
        _ = c * (x - K) + d * (y - K) := by ring
        _ ≤ c * max (x - K) 0 + d * max (y - K) 0 :=
              add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
    · exact mul_nonneg hc (le_max_right _ _)
    · exact mul_nonneg hd (le_max_right _ _)
  have hH_mono : MonotoneOn H (Set.Icc (∑ i : Fin d, a i) (∑ i : Fin d, b i)) :=
    fun _ _ _ _ huv ↦ max_le_max_right 0 (sub_le_sub_right huv K)
  exact ⟨(isOptimalRiskCoupling_comp_sum hα hH_conv hsupp).1,
    maxSpectralRisk_comp_sum_eq_integral hα hH_conv hH_mono hsupp⟩

private lemma map_sComonotone_twoPoint_const {u v c₁ c₂ : ℝ} (huv : u < v)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) (hf1 : f ![u, u] = c₁) (hf2 : f ![v, v] = c₂) :
    (sComonotoneCoupling Set.univ (fun _ : Fin 2 ↦
      (2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v)).map f =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac c₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac c₂ := by
  let μ : Fin 2 → Measure ℝ :=
    fun _ ↦ (2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v
  have hG_m : Measurable (fun m (j : Fin 2) ↦ comonotoneCoord Set.univ μ j m) :=
    Measurable.of_eval fun j ↦ measurable_comonotoneCoord Set.univ μ j
  rw [sComonotoneCoupling_def, Measure.map_map hf hG_m, volume_restrict_Ioo_split_half,
    Measure.map_add _ _ (hf.comp hG_m)]
  have hae1 : (f ∘ fun m (j : Fin 2) ↦ comonotoneCoord Set.univ μ j m) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))] fun _ ↦ c₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
    have hq := twoPoint_quantile_eq huv ⟨hm.1, by linarith [hm.2]⟩
    have hval : (μ 0).quantile m = u := by dsimp [μ]; rw [hq, ite_eq_left hm.2.le]
    have hvec : (fun j : Fin 2 ↦ comonotoneCoord Set.univ μ j m) = ![u, u] := by
      ext j; rw [comonotoneCoord_of_mem (Set.mem_univ j) m]; fin_cases j <;> exact hval
    rw [Function.comp_apply, hvec, hf1]
  have hae2 : (f ∘ fun m (j : Fin 2) ↦ comonotoneCoord Set.univ μ j m) =ᵐ[
      volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)] fun _ ↦ c₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
    have hq := twoPoint_quantile_eq huv ⟨by linarith [hm.1], hm.2⟩
    have hval : (μ 0).quantile m = v := by
      dsimp [μ]; rw [hq, ite_eq_right (not_le.mpr hm.1)]
    have hvec : (fun j : Fin 2 ↦ comonotoneCoord Set.univ μ j m) = ![v, v] := by
      ext j; rw [comonotoneCoord_of_mem (Set.mem_univ j) m]; fin_cases j <;> exact hval
    rw [Function.comp_apply, hvec, hf2]
  rw [Measure.map_congr hae1, Measure.map_congr hae2, Measure.map_const, Measure.map_const,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioo, Real.volume_Ioo,
    show (1 / 2 : ℝ) - 0 = (2 : ℝ)⁻¹ by norm_num,
    show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma integral_esHalf_twoPoint_sum {u v c : ℝ} (huv : u < v) {H : ℝ → ℝ}
    (hc : H (v + v) = c) :
    (∫ m in Set.Ioo (0 : ℝ) 1, esSpectrum (1 / 2) m * H (∑ _j : Fin 2,
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v).quantile m)) = c :=
  integral_esHalf_eq_of_eq_Ioo fun m hm ↦ by
    rw [Fin.sum_univ_two, twoPoint_quantile_eq huv ⟨by linarith [hm.1], hm.2⟩,
      ite_eq_right (not_le.mpr hm.1), hc]

/-- **Example 25 counterexample (signed quadratic portfolio)**: for `d = 2`, `m₀ = 1 / 2`,
`α = esSpectrum (1 / 2)`, `a = ![-2, -2]`, `b = ![1, 1]`, and `μ₀ = μ₁ = (1/2)(δ_{-2} + δ₁)`,
`b(x) = (x₀ + x₁)^2` is strictly supermodular, yet is not coordinatewise monotone (`Theorem 22`
does not apply), and while `sComonotoneCoupling Set.univ μ` remains optimal with `maxSpectralRisk`
equal to `16`, eq. (10)'s quantile-integral formula `∫ α(m) * (∑ (μ j).quantile m)^2 dm` evaluates
to `4 ≠ 16`. -/
theorem counterexample_example25_sq_sum_signed :
    let α : ℝ → ℝ := esSpectrum (1 / 2)
    let a : Fin 2 → ℝ := ![-2, -2]
    let b : Fin 2 → ℝ := ![1, 1]
    let μ : Fin 2 → Measure ℝ :=
      fun _ ↦ (2⁻¹ : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (∑ i, x i) ^ 2
    IsNormalizedBoundedSpectrum α ∧
      IsStrictlySupermodularOn a b f ∧
      (∀ j, IsProbabilityMeasure (μ j)) ∧
      (∀ j, μ j (Set.Icc (a j) (b j)) = 1) ∧
      ¬ IsCoordMonotoneWrt a b Set.univ f ∧
      IsOptimalRiskCoupling α f μ (sComonotoneCoupling Set.univ μ) ∧
      maxSpectralRisk α f μ = 16 ∧
      (∫ m in Set.Ioo (0 : ℝ) 1, α m * (∑ j : Fin 2, (μ j).quantile m) ^ 2) = 4 := by
  let α : ℝ → ℝ := esSpectrum (1 / 2)
  let a : Fin 2 → ℝ := ![-2, -2]
  let b : Fin 2 → ℝ := ![1, 1]
  let μ : Fin 2 → Measure ℝ :=
    fun _ ↦ (2⁻¹ : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (∑ i, x i) ^ 2
  have hα_norm : IsNormalizedBoundedSpectrum α :=
    isNormalizedBoundedSpectrum_esSpectrum ⟨by norm_num, by norm_num⟩
  have hf_ss : IsStrictlySupermodularOn a b f := isStrictlySupermodularOn_sq_sum a b
  have hprob_μ : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun _ ↦
    twoPoint_isProbabilityMeasure (-2) 1
  have hsupp : ∀ j : Fin 2, μ j (Set.Icc (a j) (b j)) = 1 := fun j ↦ by
    have ha_j : a j = -2 := by fin_cases j <;> rfl
    have hb_j : b j = 1 := by fin_cases j <;> rfl
    rw [ha_j, hb_j]
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_apply, Set.mem_Icc, Pi.one_apply, smul_eq_mul]
    norm_num [ENNReal.inv_two_add_inv_two]
  have hnot_mono : ¬ IsCoordMonotoneWrt a b Set.univ f := by
    intro hm
    rw [isCoordMonotoneWrt_iff] at hm
    have h0 := (hm 0).1 (Set.mem_univ 0)
      ![-2, 0] (mem_box_iff.mpr fun j ↦ by fin_cases j <;> simp [a, b]; norm_num)
      ![0, 0] (mem_box_iff.mpr fun j ↦ by fin_cases j <;> simp [a, b])
      (fun j hj ↦ by fin_cases j <;> simp_all) (by simp)
    dsimp [f] at h0
    norm_num [Fin.sum_univ_two] at h0
  obtain ⟨hopt, hmax_eq⟩ := @isOptimalRiskCoupling_sq_sum 2 _ α
    (isNormalizedBoundedSpectrum_iff.mp hα_norm).1 a b μ hprob_μ hsupp
  have hf_meas : Measurable f := (measurable_sum_real 2).pow_const 2
  have hmap_com := map_sComonotone_twoPoint_const (by norm_num : (-2 : ℝ) < 1) hf_meas
    (c₁ := 16) (c₂ := 4)
    (by dsimp [f]; norm_num [Fin.sum_univ_two]) (by dsimp [f]; norm_num [Fin.sum_univ_two])
  have hmax_val : maxSpectralRisk α f μ = 16 := by
    rw [hmax_eq, hmap_com, add_comm]
    exact spectralRiskMeasure_esHalf_twoPoint (by norm_num)
  have hint_eq10 : (∫ m in Set.Ioo (0 : ℝ) 1, α m * (∑ j : Fin 2, (μ j).quantile m) ^ 2) = 4 :=
    integral_esHalf_twoPoint_sum (by norm_num : (-2 : ℝ) < 1) (H := fun z ↦ z ^ 2) (by norm_num)
  exact ⟨hα_norm, hf_ss, hprob_μ, hsupp, hnot_mono, hopt, hmax_val, hint_eq10⟩

/-- **Example 25 counterexample (smooth convex non-monotone function of the sum)**: for `d = 2`,
`m₀ = 1 / 2`, `α = esSpectrum (1 / 2)`, `a = ![0, 0]`, `b = ![1, 1]`, `H z = -z`, and
`μ₀ = μ₁ = (1/2)(δ₀ + δ₁)`, `H` is `C^2` and convex on `ℝ` and `x ↦ H (x₀ + x₁)` is
supermodular, yet `x ↦ H (x₀ + x₁)` fails coordinatewise monotonicity (`Theorem 22` does not
apply), and while `sComonotoneCoupling Set.univ μ` remains optimal with `maxSpectralRisk` equal to
`0`, eq. (10)'s quantile-integral formula `∫ α(m) * H (∑ (μ j).quantile m) dm` evaluates to
`-2 ≠ 0`. -/
theorem counterexample_example25_convex_nonmonotone :
    let α : ℝ → ℝ := esSpectrum (1 / 2)
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let H : ℝ → ℝ := fun z ↦ -z
    let μ : Fin 2 → Measure ℝ :=
      fun _ ↦ (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ H (∑ i, x i)
    IsNormalizedBoundedSpectrum α ∧
      ContDiff ℝ 2 H ∧
      ConvexOn ℝ Set.univ H ∧
      IsSupermodularOn a b f ∧
      (∀ j, IsProbabilityMeasure (μ j)) ∧
      (∀ j, μ j (Set.Icc (a j) (b j)) = 1) ∧
      ¬ IsCoordMonotoneWrt a b Set.univ f ∧
      IsOptimalRiskCoupling α f μ (sComonotoneCoupling Set.univ μ) ∧
      maxSpectralRisk α f μ = 0 ∧
      (∫ m in Set.Ioo (0 : ℝ) 1, α m * H (∑ j : Fin 2, (μ j).quantile m)) = -2 := by
  let α : ℝ → ℝ := esSpectrum (1 / 2)
  let a : Fin 2 → ℝ := ![0, 0]
  let b : Fin 2 → ℝ := ![1, 1]
  let H : ℝ → ℝ := fun z ↦ -z
  let μ : Fin 2 → Measure ℝ :=
    fun _ ↦ (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ H (∑ i, x i)
  have hα_norm : IsNormalizedBoundedSpectrum α :=
    isNormalizedBoundedSpectrum_esSpectrum ⟨by norm_num, by norm_num⟩
  have hH_c2 : ContDiff ℝ 2 H := contDiff_id.neg
  have hH_conv : ConvexOn ℝ Set.univ H :=
    ⟨convex_univ, fun x _ y _ c d _ _ hcd ↦ by simp only [H, smul_eq_mul]; nlinarith⟩
  have hf_sm : IsSupermodularOn a b f := isSupermodularOn_comp_sum a b hH_c2 hH_conv
  have hprob_μ : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun _ ↦
    twoPoint_isProbabilityMeasure 0 1
  have hsupp : ∀ j : Fin 2, μ j (Set.Icc (a j) (b j)) = 1 := fun j ↦ by
    have ha_j : a j = 0 := by fin_cases j <;> rfl
    have hb_j : b j = 1 := by fin_cases j <;> rfl
    rw [ha_j, hb_j]
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_apply, Set.mem_Icc, Pi.one_apply, smul_eq_mul]
    norm_num [ENNReal.inv_two_add_inv_two]
  have hnot_mono : ¬ IsCoordMonotoneWrt a b Set.univ f := by
    intro hm
    rw [isCoordMonotoneWrt_iff] at hm
    have h0 := (hm 0).1 (Set.mem_univ 0)
      ![0, 0] (mem_box_iff.mpr fun j ↦ by fin_cases j <;> simp [a, b])
      ![1, 0] (mem_box_iff.mpr fun j ↦ by fin_cases j <;> simp [a, b])
      (fun j hj ↦ by fin_cases j <;> simp_all) (by simp)
    dsimp [f, H] at h0
    norm_num [Fin.sum_univ_two] at h0
  obtain ⟨hopt, hmax_eq⟩ := @isOptimalRiskCoupling_comp_sum 2 _ α
    (isNormalizedBoundedSpectrum_iff.mp hα_norm).1 a b H hH_conv μ hprob_μ hsupp
  have hf_meas : Measurable f := (measurable_sum_real 2).neg
  have hmap_com := map_sComonotone_twoPoint_const (by norm_num : (0 : ℝ) < 1) hf_meas
    (c₁ := 0) (c₂ := -2)
    (by dsimp [f, H]; norm_num [Fin.sum_univ_two]) (by dsimp [f, H]; norm_num [Fin.sum_univ_two])
  have hmax_val : maxSpectralRisk α f μ = 0 := by
    rw [hmax_eq, hmap_com, add_comm]
    exact spectralRiskMeasure_esHalf_twoPoint (by norm_num)
  have hint_eq10 :
      (∫ m in Set.Ioo (0 : ℝ) 1, α m * H (∑ j : Fin 2, (μ j).quantile m)) = -2 :=
    integral_esHalf_twoPoint_sum (by norm_num : (0 : ℝ) < 1) (H := H) (by dsimp [H]; norm_num)
  exact ⟨hα_norm, hH_c2, hH_conv, hf_sm, hprob_μ, hsupp, hnot_mono, hopt, hmax_val, hint_eq10⟩

end Papers.arxiv_2211_07694

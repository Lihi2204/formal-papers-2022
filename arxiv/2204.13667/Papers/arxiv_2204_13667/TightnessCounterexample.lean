module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2204_13667.FourierStieltjes
public import Papers.arxiv_2204_13667.ZolotarevKernel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# QID Weak-Limit Non-Closure and Counterexamples to Literal Tightness in Theorem 4

Counterexamples and sharpness results on canonical cumulative distribution functions and
Zolotarev spectral pairs under standard Lean axioms (`arXiv:2204.13667v1`, Section 3):
non-closure of `IsQuasiInfinitelyDivisibleCdf` under weak convergence when `\eqref{assum_UNB_Gn}`
and `\eqref{assum_GnNeg}` are omitted, stationary discrepancy for `1 - |G_n^-|(r) + |G_n^-|(-r)`
on `bernoulliCdf (1 / 3)`, and a genuine QID counterexample to the literal implication of
Theorem 4.

## Main declarations

* `Papers.arxiv_2204_13667.not_isQuasiInfinitelyDivisibleCdf_bernoulliCdf_half`,
  `exists_weak_limit_qid_not_qid`, `not_tendsto_literal_tightness_bernoulliCdf_third`.
* `Papers.arxiv_2204_13667.cauchyCdf`, `cauchyCdf_def`, `hasQIDSpectralPair_cauchyCdf`,
  `exists_qid_counterexample_literal_theorem4`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 3 (`main.tex` line 352, remark following Corollary 2
  `\label{co_suff}`): `not_isQuasiInfinitelyDivisibleCdf_bernoulliCdf_half`,
  `exists_weak_limit_qid_not_qid`.
* `arXiv:2204.13667v1`, Section 3 (`main.tex` lines 304–311, Theorem 4 `\label{th_LPS2}`):
  `not_tendsto_literal_tightness_bernoulliCdf_third`,
  `exists_qid_counterexample_literal_theorem4`.

## Formalization Notes

In `arXiv:2204.13667v1`, Section 3, Theorem 4 (`\label{th_LPS2}`, `main.tex` line 308), the
displayed tightness hypothesis on `G_n^-` is written with constant `1` as
`lim_{r → ∞} sup_{n ∈ ℕ} (1 - |G_n^-|(r) + |G_n^-|(-r)) = 0` rather than
`lim_{r → ∞} sup_{n ∈ ℕ} (‖G_n^-‖ - |G_n^-|(r) + |G_n^-|(-r)) = 0`. On `bernoulliCdf (1 / 3)`
(`not_tendsto_literal_tightness_bernoulliCdf_third`), `‖G^-‖ < 1` so the literal expression tends
to `1 - ‖G^-‖ ≠ 0`; calibrating `‖G_disc^-‖ = 1` and alternating with oscillatory Cauchy QID laws
(`exists_qid_counterexample_literal_theorem4`) refutes `WeaklyConvergesBV G_seq G`.
-/

public section
namespace Papers.arxiv_2204_13667
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal FourierTransform NNReal Topology

/-! ### Part 1: Non-closure of quasi-infinitely divisible laws under weak convergence -/

/-- The symmetric Bernoulli distribution function `bernoulliCdf (1 / 2)` is not quasi-infinitely
divisible because its characteristic function vanishes at `π`. -/
theorem not_isQuasiInfinitelyDivisibleCdf_bernoulliCdf_half :
    ¬ IsQuasiInfinitelyDivisibleCdf (bernoulliCdf (1 / 2)) := by
  rw [isQuasiInfinitelyDivisibleCdf_def]; rintro ⟨_, _, h⟩; refine h.charFunCdf_ne_zero Real.pi ?_
  rw [charFunCdf_bernoulliCdf, Complex.exp_pi_mul_I]; norm_num

/-- Quasi-infinitely divisible distribution functions are not closed under weak convergence:
`bernoulliCdf (1 / 2 - 1 / (n + 3))` is quasi-infinitely divisible for every `n : ℕ` and
converges weakly to `bernoulliCdf (1 / 2)`, which is not quasi-infinitely divisible. -/
theorem exists_weak_limit_qid_not_qid :
    ∃ (F_seq : ℕ → ℝ → ℝ) (F : ℝ → ℝ), (∀ n, IsQuasiInfinitelyDivisibleCdf (F_seq n)) ∧
      IsCdf F ∧ WeaklyConvergesBV F_seq F ∧ ¬ IsQuasiInfinitelyDivisibleCdf F := by
  let a_seq : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / (n + 3 : ℝ)
  have ha (n : ℕ) : a_seq n ∈ Ioo (0 : ℝ) (1 / 2) := by
    have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
      (by exact_mod_cast Nat.le_add_left 3 n : (3 : ℝ) ≤ n + 3)
    exact ⟨by dsimp [a_seq]; linarith,
      by dsimp [a_seq]; linarith [show 0 < 1 / (n + 3 : ℝ) by positivity]⟩
  have hF : IsCdf (bernoulliCdf (1 / 2)) := isCdf_bernoulliCdf ⟨by norm_num, by norm_num⟩
  refine ⟨fun n ↦ bernoulliCdf (a_seq n), bernoulliCdf (1 / 2),
    fun n ↦ isQuasiInfinitelyDivisibleCdf_bernoulliCdf (ha n), hF, ?_,
    not_isQuasiInfinitelyDivisibleCdf_bernoulliCdf_half⟩
  refine weaklyConvergesBV_of_tendsto_on_dense
    (fun n ↦ (hasQIDSpectralPair_bernoulliCdf (ha n)).isCdf) hF dense_univ fun x _ ↦ ?_
  have h0 : Tendsto (fun n : ℕ ↦ 1 / (n + 3 : ℝ)) atTop (nhds 0) := (((tendsto_add_atTop_iff_nat
    2).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))).congr fun n ↦ by push_cast; ring
  have ha_t : Tendsto a_seq atTop (nhds (1 / 2)) := by
    simpa [a_seq] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
  simp only [bernoulliCdf_def]; exact ((tendsto_const_nhds.sub ha_t).mul_const _).add
    (ha_t.mul_const _)

/-! ### Part 2: Jordan negative part of `bernoulliSpectralG` and stationary discrepancy -/

private noncomputable abbrev bernoulliDiracMeasure (w : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (k + 1 : ℝ)
private lemma abs_bernoulliAtomWeight_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (k : ℕ) :
    |bernoulliAtomWeight a k| ≤ (a / (1 - a)) ^ (k + 1) / (k + 1 : ℝ) := by
  have hr0 : 0 ≤ a / (1 - a) := div_nonneg ha0 (by linarith)
  rw [bernoulliAtomWeight_def, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity)), abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
private lemma summable_abs_bernoulliAtom {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    Summable (fun k : ℕ ↦ |bernoulliAtomWeight a k|) := by
  set r : ℝ := a / (1 - a); have hr0 : 0 ≤ r := div_nonneg ha.1.le (by linarith [ha.2])
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ (abs_bernoulliAtomWeight_le ha.1.le (by linarith [ha.2]) k).trans
      (div_le_self (pow_nonneg hr0 _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))))
    ((summable_geometric_of_lt_one hr0 ((div_lt_one (by linarith [ha.2])).mpr
      (by linarith [ha.2]))).comp_injective Nat.succ_injective)
private lemma isFiniteMeasure_bernoulliDiracMeasure {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) : IsFiniteMeasure (bernoulliDiracMeasure w) := by
  refine ⟨?_⟩; rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]
  exact ENNReal.ofReal_lt_top
private lemma signedMeasure_ext_of_Iic_eq {μ ν : SignedMeasure ℝ}
    (h : ∀ x : ℝ, μ (Iic x) = ν (Iic x)) : μ = ν := by
  have hadd (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (s : Set ℝ) :
      ((μ₁ + μ₂) s).toReal = μ₁.real s + μ₂.real s := by
    simp [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def]
  have heq : μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart =
      ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart :=
    Measure.ext_of_Iic _ _ fun x ↦ (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).mp <| by
        have hx := h x; rw [μ.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic,
          ν.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic] at hx
        rw [hadd, hadd]; linarith
  ext s hs; rw [μ.apply_eq_posPart_real_sub_negPart_real hs,
    ν.apply_eq_posPart_real_sub_negPart_real hs]
  have hs' := congr_arg (fun ρ : Measure ℝ ↦ (ρ s).toReal) heq; simp only [hadd] at hs'; linarith
private lemma bv_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsRightContBVZeroAtBot (fun x ↦ μ.real (Iic x)) := by
  by_cases hμ : μ univ = 0
  · exact (funext fun _ ↦ by simp [Measure.measure_univ_eq_zero.mp hμ] :
      (fun x ↦ μ.real (Iic x)) = 0) ▸ .zero
  · let ρ : Measure ℝ := (μ univ)⁻¹ • μ
    have : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _)]⟩
    have hne : (μ univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μ _⟩
    have heq : (fun x ↦ μ.real (Iic x)) = fun x ↦ μ.real univ * cdf ρ x := funext fun x ↦ by
      simp [ρ, cdf_eq_real, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
        mul_inv_cancel₀ hne]
    exact heq ▸ (isRightContBVZeroAtBot_of_isCdf (isCdf_cdf ρ)).const_mul (μ.real univ)
private lemma signedStieltjesMeasure_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    signedStieltjesMeasure (fun x ↦ μ.real (Iic x)) = μ.toSignedMeasure :=
  signedMeasure_ext_of_Iic_eq fun x ↦ by
    rw [signedStieltjesMeasure_Iic (bv_measureReal_Iic μ) x,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic]
private lemma toJordanDecomposition_bernoulliSpectralG {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    let wp := fun k ↦ max (bernoulliAtomWeight a k) 0
    let wn := fun k ↦ max (-bernoulliAtomWeight a k) 0
    ∃ (hp : IsFiniteMeasure (bernoulliDiracMeasure wp))
      (hn : IsFiniteMeasure (bernoulliDiracMeasure wn))
      (hms : bernoulliDiracMeasure wp ⟂ₘ bernoulliDiracMeasure wn),
      (signedStieltjesMeasure (bernoulliSpectralG a)).toJordanDecomposition =
        @JordanDecomposition.mk ℝ _ (bernoulliDiracMeasure wp) (bernoulliDiracMeasure wn)
          hp hn hms := by
  intro wp wn; have habs := summable_abs_bernoulliAtom ha
  have hwp : Summable wp := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    (fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)) habs
  have hwn : Summable wn := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    (fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)) habs
  let hp := isFiniteMeasure_bernoulliDiracMeasure (fun _ ↦ le_max_right _ _) hwp
  let hn := isFiniteMeasure_bernoulliDiracMeasure (fun _ ↦ le_max_right _ _) hwn
  let S : Set ℝ := range fun k : {k : ℕ // bernoulliAtomWeight a k < 0} ↦ (k.1 + 1 : ℝ)
  have hSm : MeasurableSet S := (countable_range _).measurableSet
  have hms : bernoulliDiracMeasure wp ⟂ₘ bernoulliDiracMeasure wn := ⟨S, hSm, by
    rw [Measure.sum_apply _ hSm, tsum_eq_zero_iff]; intro k
    rw [smul_apply, Measure.dirac_apply' _ hSm]; by_cases hk : (k + 1 : ℝ) ∈ S
    · rcases hk with ⟨⟨j, hj⟩, hjk⟩
      cases Nat.cast_injective (by linarith : (j : ℝ) = k); simp [wp, max_eq_right hj.le]
    · simp [indicator_of_notMem hk], by
    rw [Measure.sum_apply _ hSm.compl, tsum_eq_zero_iff]; intro k
    rw [smul_apply, Measure.dirac_apply' _ hSm.compl]; by_cases hk : bernoulliAtomWeight a k < 0
    · rw [indicator_of_notMem (notMem_compl_iff.mpr (⟨⟨k, hk⟩, rfl⟩ : (k + 1 : ℝ) ∈ S)),
        smul_zero]
    · push Not at hk; simp [show wn k = 0 from max_eq_right (by linarith)]⟩
  refine ⟨hp, hn, hms, SignedMeasure.toJordanDecomposition_eq ?_⟩
  rw [show bernoulliSpectralG a = (fun x ↦ (bernoulliDiracMeasure wp).real (Iic x)) -
    fun x ↦ (bernoulliDiracMeasure wn).real (Iic x) from funext (bernoulliSpectralG_def a),
    signedStieltjesMeasure_sub (bv_measureReal_Iic _) (bv_measureReal_Iic _),
    signedStieltjesMeasure_measureReal_Iic, signedStieltjesMeasure_measureReal_Iic,
    JordanDecomposition.toSignedMeasure]
private lemma hahnJordanNeg_bernoulliSpectralG_of_lt_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    {x : ℝ} (hx : x < 1) : hahnJordanNeg (bernoulliSpectralG a) x = 0 := by
  obtain ⟨_, _, _, hjd⟩ := toJordanDecomposition_bernoulliSpectralG ha
  rw [hahnJordanNeg_apply, hjd]; dsimp only
  rw [measureReal_def, Measure.sum_apply _ measurableSet_Iic, tsum_eq_zero_iff.mpr fun k ↦ by
    have hk : (k + 1 : ℝ) ∉ Iic x := by
      rw [mem_Iic, not_le]; linarith [Nat.cast_nonneg (α := ℝ) k]
    simp [smul_apply, Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem hk],
    ENNReal.toReal_zero]
private lemma totalVariationReal_hahnJordanNeg_bernoulliSpectralG {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) : totalVariationReal (hahnJordanNeg (bernoulliSpectralG a)) =
      ∑' k : ℕ, max (-bernoulliAtomWeight a k) 0 := by
  have hbv := (hasQIDSpectralPair_bernoulliCdf ha).bv_spectral
  obtain ⟨_, _, _, hjd⟩ := toJordanDecomposition_bernoulliSpectralG ha
  let wn := fun k ↦ max (-bernoulliAtomWeight a k) 0
  have hwn : Summable wn := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    (fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)) (summable_abs_bernoulliAtom ha)
  rw [hbv.totalVariationReal_hahnJordanNeg, ← signedStieltjesMeasure_univ hbv.bv_hahnJordanNeg,
    hbv.signedStieltjesMeasure_hahnJordanNeg, hjd]; dsimp only
  rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def,
    Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_right _ _) hwn]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_right _ _)

/-- On the stationary quasi-infinitely divisible distribution `bernoulliCdf (1 / 3)`, the
Hahn–Jordan negative spectral variation satisfies
`totalVariationReal (hahnJordanNeg (bernoulliSpectralG (1 / 3))) < 1`, so
`1 - |G^-|(r) + |G^-|(-r)` fails to tend to `0` as `r → ∞`, whereas the `‖G^-‖`-tail expression
tends to `0`. -/
theorem not_tendsto_literal_tightness_bernoulliCdf_third :
    totalVariationReal (hahnJordanNeg (bernoulliSpectralG (1 / 3))) < 1 ∧
    ¬ Filter.Tendsto (fun r ↦ ⨆ _ : ℕ, (1 -
        prefixVariationReal (hahnJordanNeg (bernoulliSpectralG (1 / 3))) r +
        prefixVariationReal (hahnJordanNeg (bernoulliSpectralG (1 / 3))) (-r)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun r ↦ ⨆ _ : ℕ,
        (totalVariationReal (hahnJordanNeg (bernoulliSpectralG (1 / 3))) -
        prefixVariationReal (hahnJordanNeg (bernoulliSpectralG (1 / 3))) r +
        prefixVariationReal (hahnJordanNeg (bernoulliSpectralG (1 / 3))) (-r)))
      Filter.atTop (nhds 0) := by
  have ha : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  set G := bernoulliSpectralG (1 / 3)
  have hbv_neg : IsRightContBVZeroAtBot (hahnJordanNeg G) :=
    (hasQIDSpectralPair_bernoulliCdf ha).bv_spectral.bv_hahnJordanNeg
  have hlt1 : totalVariationReal (hahnJordanNeg G) < 1 := by
    let wn := fun k : ℕ ↦ max (-bernoulliAtomWeight (1 / 3) k) 0
    have hwn : Summable wn := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)) (summable_abs_bernoulliAtom ha)
    rw [totalVariationReal_hahnJordanNeg_bernoulliSpectralG ha, hwn.tsum_eq_zero_add]
    have hw0 : wn 0 = 0 := by
      dsimp [wn]; rw [bernoulliAtomWeight_def]; push_cast; rw [max_eq_right (by norm_num)]
    have hle_g (k : ℕ) : wn (k + 1) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      refine max_le ((neg_le_abs _).trans ?_) (by positivity)
      have hb := abs_bernoulliAtomWeight_le (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (k + 1)
      rw [show ((1 / 3 : ℝ) / (1 - 1 / 3)) = 1 / 2 by norm_num] at hb
      exact hb.trans ((div_le_self (by positivity)
        (by exact_mod_cast Nat.le_add_left 1 (k + 1))).trans_eq (by ring))
    have hts := Summable.tsum_le_tsum hle_g (hwn.comp_injective Nat.succ_injective)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hts; linarith
  have ht_pos := hbv_neg.tendsto_prefixVariationReal_atTop
  have ht_neg : Tendsto (fun r ↦ prefixVariationReal (hahnJordanNeg G) (-r)) atTop (nhds 0) :=
    hbv_neg.bv_prefixVariationReal.tendsto_atBot.comp tendsto_neg_atTop_atBot
  refine ⟨hlt1, fun hbad ↦ ?_, ?_⟩
  · have ht_lit : Tendsto (fun r ↦ ⨆ _ : ℕ, (1 - prefixVariationReal (hahnJordanNeg G) r +
        prefixVariationReal (hahnJordanNeg G) (-r))) atTop
        (nhds (1 - totalVariationReal (hahnJordanNeg G))) := by
      simp_rw [ciSup_const]
      simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_pos).add ht_neg
    linarith [tendsto_nhds_unique hbad ht_lit]
  · simp_rw [ciSup_const]; simpa only [sub_self, add_zero] using
      ((tendsto_const_nhds (x := totalVariationReal (hahnJordanNeg G))).sub ht_pos).add ht_neg

/-! ### Part 3A: Standard Cauchy QID spectral pair and signed-density integration -/

private noncomputable def cumDensity (ρ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Iic x, ρ u
private lemma bv_and_stieltjes_cumDensity {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ : Integrable ρ volume) : IsRightContBVZeroAtBot (cumDensity ρ) ∧
      signedStieltjesMeasure (cumDensity ρ) = volume.withDensityᵥ ρ ∧
      ∀ {φ : ℝ → ℂ}, Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
        stieltjesIntegral (cumDensity ρ) φ = ∫ u : ℝ, (ρ u : ℂ) * φ u := by
  let μp := volume.withDensity (fun u ↦ ENNReal.ofReal (max (ρ u) 0))
  let μn := volume.withDensity (fun u ↦ ENNReal.ofReal (max ((-ρ) u) 0))
  let _ : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hρ.pos_part.2
  let _ : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hρ.neg.pos_part.2
  have hreal (g : ℝ → ℝ) (hg : Integrable g volume) (hnn : ∀ u, 0 ≤ g u) (x : ℝ) :
      (volume.withDensity (fun u ↦ ENNReal.ofReal (g u))).real (Iic x) = ∫ u in Iic x, g u := by
    rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hg.aestronglyMeasurable.restrict]
  have hmax (r : ℝ) : max r 0 - max (-r) 0 = r := by rcases le_total r 0 with h | h <;> simp [h]
  have hcum : cumDensity ρ = fun x ↦ μp.real (Iic x) - μn.real (Iic x) := funext fun x ↦ by
    dsimp only [cumDensity, μp, μn]; rw [hreal _ hρ.pos_part (fun _ ↦ le_max_right _ _) x,
      hreal _ hρ.neg.pos_part (fun _ ↦ le_max_right _ _) x,
      ← integral_sub hρ.pos_part.integrableOn hρ.neg.pos_part.integrableOn]
    exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ (hmax _).symm
  have hbv : IsRightContBVZeroAtBot (cumDensity ρ) :=
    hcum ▸ (bv_measureReal_Iic μp).sub (bv_measureReal_Iic μn)
  have hsm : signedStieltjesMeasure (cumDensity ρ) = volume.withDensityᵥ ρ :=
    signedMeasure_ext_of_Iic_eq fun x ↦ by
      rw [signedStieltjesMeasure_Iic hbv x, withDensityᵥ_apply hρ measurableSet_Iic, cumDensity]
  refine ⟨hbv, hsm, fun {φ} hφ ⟨C, hC⟩ ↦ ?_⟩
  have hjd := SignedMeasure.toJordanDecomposition_eq_of_eq_add_withDensity
    (s := signedStieltjesMeasure (cumDensity ρ)) (t := 0) hρ_meas hρ
    VectorMeasure.MutuallySingular.zero_left (by rw [zero_add, hsm])
  have hint_wd (g : ℝ → ℝ) (hg_m : Measurable g) (hg : Integrable g volume) :
      (∫ u, φ u ∂volume.withDensity (fun u ↦ ENNReal.ofReal (g u))) =
        ∫ u : ℝ, ((max (g u) 0 : ℝ) : ℂ) * φ u ∧
        Integrable (fun u : ℝ ↦ ((max (g u) 0 : ℝ) : ℂ) * φ u) volume := by
    have hto (u : ℝ) : (ENNReal.ofReal (g u)).toReal = max (g u) 0 := by
      rcases le_total 0 (g u) with h | h
      · rw [ENNReal.toReal_ofReal h, max_eq_left h]
      · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_right h]
    have hpi : Integrable (fun u : ℝ ↦ ((max (g u) 0 : ℝ) : ℂ) * φ u) volume := by
      refine (hg.pos_part.mul_const (max C 0)).mono'
        ((Complex.continuous_ofReal.measurable.comp (hg_m.max measurable_const)).mul
          hφ).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left ((hC u).trans (le_max_left C 0)) (le_max_right _ _)
    refine ⟨?_, hpi⟩; rw [integral_withDensity_eq_integral_toReal_smul hg_m.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [hto u, Complex.real_smul])
  obtain ⟨hIp, hIntp⟩ := hint_wd ρ hρ_meas hρ
  obtain ⟨hIn, hIntn⟩ := hint_wd (-ρ) hρ_meas.neg hρ.neg
  rw [stieltjesIntegral_def, hjd]; dsimp only [Pi.neg_apply] at hIn hIntn ⊢
  simp only [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_posPart,
    JordanDecomposition.zero_negPart, zero_add]
  rw [hIp, hIn, ← integral_sub hIntp hIntn]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; have hm : ((max (ρ u) 0 : ℝ) : ℂ) - ((max (-ρ u) 0 : ℝ) : ℂ) = (ρ u : ℂ) := by
    exact_mod_cast hmax (ρ u)
  linear_combination hm * φ u
private lemma stieltjesIntegralReal_cumDensity {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ : Integrable ρ volume) {h : ℝ → ℝ} (hh : Measurable h) (C : ℝ) (hC : ∀ x, |h x| ≤ C) :
    stieltjesIntegralReal (cumDensity ρ) h = ∫ u : ℝ, ρ u * h u := by
  have hm : Measurable (fun x : ℝ ↦ (h x : ℂ)) := Complex.continuous_ofReal.measurable.comp hh
  have h1 := (bv_and_stieltjes_cumDensity hρ_meas hρ).2.2 hm ⟨C, fun x ↦ by simpa using hC x⟩
  rw [stieltjesIntegral_ofReal] at h1
  have h2 : (∫ u : ℝ, (ρ u : ℂ) * (h u : ℂ)) = ((∫ u : ℝ, ρ u * h u : ℝ) : ℂ) := by
    simpa using integral_complex_ofReal (f := fun u ↦ ρ u * h u)
  exact Complex.ofReal_injective (h1.trans h2)
private lemma cdfProbabilityMeasure_cdf_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (cdfProbabilityMeasure (isCdf_cdf ν) : Measure ℝ) = ν := by
  have ht : Tendsto (isCdf_cdf ν).toStieltjesFunction atBot (nhds 0) := by
    rw [IsCdf.coe_toStieltjesFunction]; exact (isCdf_cdf ν).tendsto_atBot
  exact Measure.ext_of_Iic _ _ fun x ↦ by
    rw [coe_cdfProbabilityMeasure, (isCdf_cdf ν).toStieltjesFunction.measure_Iic ht x,
      IsCdf.coe_toStieltjesFunction, sub_zero, cdf_eq_real, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top ν _)]

/-- Standard Cauchy cumulative distribution function `cdf (cauchyMeasure 0 1)`. -/
noncomputable def cauchyCdf (x : ℝ) : ℝ := cdf (ProbabilityTheory.cauchyMeasure 0 1) x

/-- Unfolding identity for `cauchyCdf`. -/
theorem cauchyCdf_def (x : ℝ) : cauchyCdf x = cdf (ProbabilityTheory.cauchyMeasure 0 1) x := (rfl)

private lemma isCdf_cauchyCdf : IsCdf cauchyCdf := isCdf_cdf (cauchyMeasure 0 1)
private lemma cauchyCdf_eq_cumDensity : cauchyCdf = cumDensity (cauchyPDFReal 0 1) :=
  funext fun x ↦ by
    have hint := integrable_cauchyPDFReal 0 (γ := 1)
    rw [cauchyCdf_def, cdf_eq_real, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, measureReal_def,
      withDensity_apply _ measurableSet_Iic, cumDensity,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ (cauchyPDF_pos 0 one_ne_zero u).le)
        hint.aestronglyMeasurable.restrict]
    exact congr_arg ENNReal.toReal
      (setLIntegral_congr_fun measurableSet_Iic fun u _ ↦ cauchyPDF_def 0 1 u)
private lemma signedStieltjesMeasure_cauchyCdf :
    signedStieltjesMeasure cauchyCdf = volume.withDensityᵥ (cauchyPDFReal 0 1) :=
  cauchyCdf_eq_cumDensity ▸ (bv_and_stieltjes_cumDensity (measurable_cauchyPDFReal 0 1)
    (integrable_cauchyPDFReal 0 (γ := 1))).2.1
private lemma stieltjesIntegral_cauchyCdf_zolotarevKernel (t : ℝ) :
    stieltjesIntegral cauchyCdf (zolotarevKernel t 1) = -((|t| : ℝ) : ℂ) := by
  rw [cauchyCdf_eq_cumDensity, (bv_and_stieltjes_cumDensity (measurable_cauchyPDFReal 0 1)
    (integrable_cauchyPDFReal 0 (γ := 1))).2.2
    (continuous_zolotarevKernel zero_lt_one t).measurable
    ⟨2 * max |t| 1 * |t| + 2 + |t| / 1, norm_zolotarevKernel_le zero_lt_one t⟩]
  have hint_prod : Integrable (fun x : ℝ ↦ (cauchyPDFReal 0 1 x : ℂ) * zolotarevKernel t 1 x)
      volume := by
    refine ((integrable_cauchyPDFReal 0 (γ := 1)).mul_const
      (2 * max |t| 1 * |t| + 2 + |t| / 1)).mono' (((Complex.continuous_ofReal.comp
        (TauCeti.Probability.contDiff_cauchyPDFReal 0 1 (n := 0)).continuous).mul
        (continuous_zolotarevKernel zero_lt_one t)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cauchyPDF_pos 0 one_ne_zero x).le]
    exact mul_le_mul_of_nonneg_left (norm_zolotarevKernel_le zero_lt_one t x)
      (cauchyPDF_pos 0 one_ne_zero x).le
  apply Complex.ext
  · rw [show (∫ x : ℝ, (cauchyPDFReal 0 1 x : ℂ) * zolotarevKernel t 1 x).re =
      ∫ x : ℝ, ((cauchyPDFReal 0 1 x : ℂ) * zolotarevKernel t 1 x).re from
      (Complex.reCLM.integral_comp_comm hint_prod).symm]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_zolotarevKernel, Complex.neg_re]
    let f_even : ℝ → ℝ := fun x ↦ -Real.pi⁻¹ * ((1 - Real.cos (t * x)) / x ^ 2)
    have hg_ae :
        (fun x : ℝ ↦ cauchyPDFReal 0 1 x * (-cosineLevyKernel t x)) =ᵐ[volume] f_even := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x (hx : x ≠ 0)
      dsimp only [f_even]; rw [cauchyPDFReal_def, cosineLevyKernel_of_ne_zero hx]
      simp only [NNReal.coe_one, sub_zero, one_pow, mul_one]
      have h1x : x ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hx, h1x, Real.pi_ne_zero]; ring
    have hint_re : Integrable f_even volume := (Complex.reCLM.integrable_comp hint_prod).congr
      (by filter_upwards [hg_ae] with x hx; simpa [Complex.mul_re, re_zolotarevKernel] using hx)
    rw [integral_congr_ae hg_ae, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_re]
    have hIic : ∫ x in (Ioi (0 : ℝ))ᶜ, f_even x = ∫ x in Ioi (0 : ℝ), f_even x := by
      rw [compl_Ioi, integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_neg_eq_self (fun x ↦ (Iio (0 : ℝ)).indicator f_even x) volume,
        ← integral_indicator measurableSet_Ioi]; congr 1; funext x; by_cases hx : 0 < x
      · rw [indicator_of_mem (neg_lt_zero.mpr hx), indicator_of_mem hx]
        dsimp only [f_even]; rw [mul_neg, Real.cos_neg, neg_sq]
      · rw [indicator_of_notMem (by simp [hx]), indicator_of_notMem hx]
    have hIoi : ∫ x in Ioi (0 : ℝ), f_even x = -|t| / 2 := by
      dsimp only [f_even]; rw [integral_const_mul]
      have hc : ∫ x in Ioi (0 : ℝ), (1 - Real.cos (t * x)) / x ^ 2 =
          ∫ x in Ioi (0 : ℝ), x ^ (-((1 : ℝ) + 1)) * (1 - Real.cos (t * x)) :=
        setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
          rw [show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num, Real.rpow_neg hx.le,
            show x ^ (2 : ℝ) = x ^ 2 by norm_num, inv_mul_eq_div]
      rw [hc, TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos zero_lt_one one_lt_two t,
        Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
        show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
      field_simp [Real.pi_ne_zero]
    rw [hIoi, hIic, hIoi]; ring
  · rw [show (∫ x : ℝ, (cauchyPDFReal 0 1 x : ℂ) * zolotarevKernel t 1 x).im =
      ∫ x : ℝ, ((cauchyPDFReal 0 1 x : ℂ) * zolotarevKernel t 1 x).im from
      (Complex.imCLM.integral_comp_comm hint_prod).symm]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.neg_im, neg_zero]
    let hodd : ℝ → ℝ := fun x ↦ cauchyPDFReal 0 1 x * (zolotarevKernel t 1 x).im
    have hodd_neg (x : ℝ) : hodd (-x) = -hodd x := by
      dsimp [hodd]; rw [show cauchyPDFReal 0 1 (-x) = cauchyPDFReal 0 1 x by
        simp [cauchyPDFReal_def]]
      have him : (zolotarevKernel t 1 (-x)).im = -(zolotarevKernel t 1 x).im := by
        by_cases hx : x = 0
        · subst hx; rw [neg_zero, zolotarevKernel_zero,
            show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_im, neg_zero]
        · rw [zolotarevKernel_of_ne_zero (neg_ne_zero.mpr hx), zolotarevKernel_of_ne_zero hx]
          have hexp (y : ℝ) : (Complex.exp (↑t * ↑y * Complex.I)).im = Real.sin (t * y) := by
            rw [show (↑t * ↑y * Complex.I : ℂ) = ↑(t * y) * Complex.I by push_cast; ring,
              Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
          simp only [div_one, one_mul, neg_sq, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, mul_zero, Complex.sub_im,
            Complex.one_im, sub_zero, hexp, mul_neg, Real.sin_neg]; ring
      rw [him, mul_neg]
    have hcomp := integral_neg_eq_self hodd volume
    simp_rw [hodd_neg] at hcomp; rw [integral_neg] at hcomp; linarith

/-- The standard Cauchy distribution function `cauchyCdf` is quasi-infinitely divisible with
Zolotarev spectral pair `(0, cauchyCdf)` at `τ = 1`. -/
theorem hasQIDSpectralPair_cauchyCdf : HasQIDSpectralPair 1 cauchyCdf 0 cauchyCdf := by
  refine ⟨zero_lt_one, isCdf_cauchyCdf, isRightContBVZeroAtBot_of_isCdf isCdf_cauchyCdf,
    fun t ↦ ?_⟩
  rw [show cauchyCdf = fun x ↦ cdf (cauchyMeasure 0 1) x from rfl,
    charFunCdf_eq_charFun (isCdf_cdf _), cdfProbabilityMeasure_cdf_eq,
    TauCeti.Probability.charFun_cauchyMeasure 0 1 t, zolotarevExponent_def,
    ← show cauchyCdf = fun x ↦ cdf (cauchyMeasure 0 1) x from rfl,
    stieltjesIntegral_cauchyCdf_zolotarevKernel]; simp

/-! ### Part 3B: Oscillatory Cauchy QID family via Fourier inversion -/

private def oscFreq (k : ℕ) : ℕ := (k + 2) ^ 3
private noncomputable def oscLeft (k : ℕ) : ℝ := 2 * Real.pi * (k + 1)
private noncomputable abbrev oscRight (k : ℕ) : ℝ := oscLeft k + 2 * Real.pi
private noncomputable abbrev oscIcc (k : ℕ) : Set ℝ := Icc (oscLeft k) (oscRight k)
private noncomputable def oscAmp : ℝ := 1 / 100000
private noncomputable def oscCos (k : ℕ) (u : ℝ) : ℝ := oscAmp * Real.cos ((oscFreq k : ℝ) * u)
private noncomputable def oscDensity (k : ℕ) : ℝ → ℝ := (oscIcc k).indicator (oscCos k)
private noncomputable def oscWeightDensity (k : ℕ) (u : ℝ) : ℝ :=
  (u ^ 2 / (1 + u ^ 2)) * oscDensity k u
private noncomputable def oscSpectralG (k : ℕ) : ℝ → ℝ :=
  cauchyCdf + cumDensity (oscWeightDensity k)
private noncomputable def oscDrift (k : ℕ) : ℝ :=
  ∫ u in (oscLeft k)..(oscRight k), Real.sin u * oscCos k u
private noncomputable def oscCharPerturb (k : ℕ) (t : ℝ) : ℂ :=
  ∫ u in (oscLeft k)..(oscRight k), Complex.exp (↑t * ↑u * Complex.I) * (oscCos k u : ℂ)
private noncomputable def oscCharDeriv1 (k : ℕ) (t : ℝ) : ℂ :=
  ∫ u in (oscLeft k)..(oscRight k),
    Complex.exp (↑t * ↑u * Complex.I) * ((Complex.I * ↑u) * (oscCos k u : ℂ))
private noncomputable def oscCharDeriv2 (k : ℕ) (t : ℝ) : ℂ :=
  ∫ u in (oscLeft k)..(oscRight k),
    Complex.exp (↑t * ↑u * Complex.I) * ((Complex.I * ↑u) * ((Complex.I * ↑u) * (oscCos k u : ℂ)))
private lemma oscFreq_pos (k : ℕ) : 0 < (oscFreq k : ℝ) := by dsimp [oscFreq]; positivity
private lemma norm_exp_mul_I (t u : ℝ) : ‖Complex.exp (↑t * ↑u * Complex.I)‖ = 1 := by
  rw [show (↑t * ↑u * Complex.I : ℂ) = ↑(t * u) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (t * u)
private lemma norm_intervalIntegral_exp_mul_cos_oscFreq_le (k : ℕ) (t : ℝ) {q q' : ℝ → ℂ} {M : ℝ}
    (hq : Continuous q) (hq' : Continuous q') (hd : ∀ u, HasDerivAt q (q' u) u) (hM0 : 0 ≤ M)
    (hb : ∀ u ∈ oscIcc k, ‖q' u‖ + |t| * ‖q u‖ ≤ M) : ‖∫ u in (oscLeft k)..(oscRight k),
      Complex.exp (↑t * ↑u * Complex.I) * (q u * (Real.cos ((oscFreq k : ℝ) * u) : ℂ))‖ ≤
        2 * Real.pi * M / (oscFreq k : ℝ) := by
  set N : ℝ := (oscFreq k : ℝ); have hN : 0 < N := oscFreq_pos k
  let ψ : ℝ → ℂ := fun u ↦ q u * Complex.exp (↑t * ↑u * Complex.I)
  let ψ' : ℝ → ℂ := fun u ↦ (q' u + (Complex.I * ↑t) * q u) * Complex.exp (↑t * ↑u * Complex.I)
  let sfun : ℝ → ℂ := fun u ↦ ((Real.sin (N * u) / N : ℝ) : ℂ)
  have hψd (u : ℝ) : HasDerivAt ψ (ψ' u) u := by
    have he := ((((hasDerivAt_id' u).ofReal_comp.const_mul (t : ℂ)).mul_const
      Complex.I).cexp).congr_deriv (by push_cast; ring :
        _ = (Complex.I * ↑t) * Complex.exp (↑t * ↑u * Complex.I))
    exact ((hd u).mul he).congr_deriv (by dsimp [ψ']; ring)
  have hsd (u : ℝ) : HasDerivAt sfun (Real.cos (N * u) : ℂ) u :=
    ((((hasDerivAt_id' u).const_mul N).sin.div_const N).congr_deriv
      (by field_simp [hN.ne'])).ofReal_comp
  have hi1 : IntervalIntegrable (fun u ↦ ψ' u * sfun u) volume (oscLeft k) (oscRight k) :=
    (by unfold ψ' sfun; fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u ↦ ψ u * (Real.cos (N * u) : ℂ)) volume (oscLeft k)
      (oscRight k) := (by unfold ψ; fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ (hψd u).mul (hsd u)) (hi1.add hi2)
  have hs0 : Real.sin (N * oscLeft k) = 0 := by
    rw [show N * oscLeft k = ((2 * oscFreq k * (k + 1) : ℕ) : ℝ) * Real.pi by
      dsimp [N, oscLeft]; push_cast; ring]; exact Real.sin_nat_mul_pi _
  have hs1 : Real.sin (N * oscRight k) = 0 := by
    rw [show N * oscRight k = ((2 * oscFreq k * (k + 2) : ℕ) : ℝ) * Real.pi by
      dsimp [N, oscLeft, oscRight]; push_cast; ring]; exact Real.sin_nat_mul_pi _
  rw [Pi.mul_apply, Pi.mul_apply, show sfun (oscRight k) = 0 by
    dsimp [sfun]; rw [hs1, zero_div, Complex.ofReal_zero],
    show sfun (oscLeft k) = 0 by dsimp [sfun]; rw [hs0, zero_div, Complex.ofReal_zero],
    mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
  have hc : (∫ u in (oscLeft k)..(oscRight k),
        Complex.exp (↑t * ↑u * Complex.I) * (q u * (Real.cos (N * u) : ℂ))) =
      ∫ u in (oscLeft k)..(oscRight k), ψ u * (Real.cos (N * u) : ℂ) :=
    intervalIntegral.integral_congr fun u _ ↦ by dsimp [ψ]; ring
  rw [hc, eq_neg_of_add_eq_zero_right hftc, norm_neg]
  have hbnd : ‖∫ u in (oscLeft k)..(oscRight k), ψ' u * sfun u‖ ≤
      (M / N) * |oscRight k - oscLeft k| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos] : oscLeft k ≤ oscRight k)] at hu
    have hψ_le : ‖ψ' u‖ ≤ M := by
      dsimp [ψ']; rw [norm_mul, norm_exp_mul_I, mul_one]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hb u ⟨hu.1.le, hu.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN]
    exact (mul_le_mul hψ_le (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hN.le)
      (by positivity) hM0).trans_eq (by ring)
  simpa [abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_div_right_comm, mul_comm] using hbnd
private lemma measurable_and_integrable_oscWeightDensity (k : ℕ) :
    Measurable (oscWeightDensity k) ∧ Integrable (oscWeightDensity k) volume := by
  have hm : Measurable (oscWeightDensity k) :=
    ((measurable_id.pow_const 2).div (measurable_const.add (measurable_id.pow_const 2))).mul
      ((by unfold oscCos; fun_prop : Measurable (oscCos k)).indicator measurableSet_Icc)
  have hdom : Integrable ((oscIcc k).indicator (fun _ ↦ oscAmp)) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine ⟨hm, hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)⟩
  by_cases hu : u ∈ oscIcc k
  · rw [oscWeightDensity, oscDensity, indicator_of_mem hu, indicator_of_mem hu, oscCos,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by unfold oscAmp; positivity)]
    exact (mul_le_of_le_one_left (by unfold oscAmp; positivity)
      ((div_le_one (by positivity)).mpr (by linarith))).trans
      (mul_le_of_le_one_right (by unfold oscAmp; positivity) (Real.abs_cos_le_one _))
  · simp [oscWeightDensity, oscDensity, indicator_of_notMem hu]
private lemma oscCharPerturb_zero (k : ℕ) : oscCharPerturb k 0 = 0 := norm_le_zero_iff.mp <| by
  simpa [oscCharPerturb, oscCos] using norm_intervalIntegral_exp_mul_cos_oscFreq_le k 0
    (q := fun _ ↦ (oscAmp : ℂ)) (q' := fun _ ↦ 0) (M := 0) continuous_const continuous_const
    (fun _ ↦ hasDerivAt_const _ _) le_rfl (fun _ _ ↦ by simp)
private lemma zolotarevExponent_oscSpectralG (k : ℕ) (t : ℝ) :
    IsRightContBVZeroAtBot (oscSpectralG k) ∧
      zolotarevExponent 1 (oscDrift k) (oscSpectralG k) t =
        -((|t| : ℝ) : ℂ) + oscCharPerturb k t := by
  obtain ⟨hm_w, hi_w⟩ := measurable_and_integrable_oscWeightDensity k
  obtain ⟨hbv_c, _, hst_c⟩ := bv_and_stieltjes_cumDensity hm_w hi_w
  refine ⟨(isRightContBVZeroAtBot_of_isCdf isCdf_cauchyCdf).add hbv_c, ?_⟩
  have hzk (W : ℝ → ℝ) : (signedStieltjesMeasure W).Integrable (zolotarevKernel t 1) :=
    integrable_signedStieltjesMeasure_of_bound W
      (continuous_zolotarevKernel zero_lt_one t).aestronglyMeasurable
      (2 * max |t| 1 * |t| + 2 + |t| / 1) (norm_zolotarevKernel_le zero_lt_one t)
  rw [zolotarevExponent_def, oscSpectralG, stieltjesIntegral_add_left
    (isRightContBVZeroAtBot_of_isCdf isCdf_cauchyCdf) hbv_c (hzk _) (hzk _),
    stieltjesIntegral_cauchyCdf_zolotarevKernel t, hst_c
      (continuous_zolotarevKernel zero_lt_one t).measurable
      ⟨2 * max |t| 1 * |t| + 2 + |t| / 1, norm_zolotarevKernel_le zero_lt_one t⟩]
  have hind : (fun u : ℝ ↦ (oscWeightDensity k u : ℂ) * zolotarevKernel t 1 u) =
      (oscIcc k).indicator
        (fun u ↦ (((u ^ 2 / (1 + u ^ 2)) * oscCos k u : ℝ) : ℂ) * zolotarevKernel t 1 u) :=
    funext fun u ↦ by by_cases hu : u ∈ oscIcc k <;> simp [oscWeightDensity, oscDensity, hu]
  rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : oscLeft k ≤ oscRight k)]
  have hc : (∫ u in (oscLeft k)..(oscRight k),
        (((u ^ 2 / (1 + u ^ 2)) * oscCos k u : ℝ) : ℂ) * zolotarevKernel t 1 u) =
      ∫ u in (oscLeft k)..(oscRight k), (Complex.exp (↑t * ↑u * Complex.I) * (oscCos k u : ℂ) -
        Complex.exp (↑(0 : ℝ) * ↑u * Complex.I) * (oscCos k u : ℂ) -
        Complex.I * ↑t * ((Real.sin u * oscCos k u : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos] : oscLeft k ≤ oscRight k)] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by dsimp [oscLeft]; positivity) hu.1
    have hu_ne : (u : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have h1u : (1 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
    rw [zolotarevKernel_of_ne_zero hu_pos.ne', div_one, one_mul, Complex.ofReal_zero, zero_mul,
      zero_mul, Complex.exp_zero]; push_cast; field_simp [hu_ne, h1u]
  have hia (s : ℝ) : IntervalIntegrable
      (fun u ↦ Complex.exp (↑s * ↑u * Complex.I) * (oscCos k u : ℂ))
      volume (oscLeft k) (oscRight k) :=
    Continuous.intervalIntegrable (by unfold oscCos; fun_prop) _ _
  have hic : IntervalIntegrable (fun u ↦ Complex.I * ↑t * ((Real.sin u * oscCos k u : ℝ) : ℂ))
      volume (oscLeft k) (oscRight k) :=
    Continuous.intervalIntegrable (by unfold oscCos; fun_prop) _ _
  rw [hc, intervalIntegral.integral_sub ((hia t).sub (hia 0)) hic,
    intervalIntegral.integral_sub (hia t) (hia 0), ← oscCharPerturb, ← oscCharPerturb,
    oscCharPerturb_zero, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, oscDrift]; ring
private lemma hasDerivAt_intervalIntegral_exp_mul (a b : ℝ) {c : ℝ → ℂ} (hc : Continuous c)
    (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ ∫ u in a..b, Complex.exp (↑t * ↑u * Complex.I) * c u)
      (∫ u in a..b, Complex.exp (↑t₀ * ↑u * Complex.I) * ((Complex.I * ↑u) * c u)) t₀ := by
  let F : ℝ → ℝ → ℂ := fun t u ↦ Complex.exp (↑t * ↑u * Complex.I) * c u
  let F' : ℝ → ℝ → ℂ := fun t u ↦ Complex.exp (↑t * ↑u * Complex.I) * ((Complex.I * ↑u) * c u)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := t₀) (s := (univ : Set ℝ))
    (bound := fun u ↦ ‖(Complex.I * (u : ℂ)) * c u‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable (by unfold F; fun_prop))
    (Continuous.intervalIntegrable (by unfold F; fun_prop) a b)
    (Continuous.aestronglyMeasurable (by unfold F'; fun_prop))
    (ae_of_all _ fun u _ t _ ↦ by dsimp [F']; rw [norm_mul, norm_exp_mul_I, one_mul])
    (Continuous.intervalIntegrable (by fun_prop) a b) (ae_of_all _ fun u _ t _ ↦ ?_)).2
  exact show HasDerivAt (fun t : ℝ ↦ F t u) (F' t u) t from
    ((((((hasDerivAt_id' t).ofReal_comp).mul_const (u : ℂ)).mul_const
      Complex.I).cexp).mul_const (c u)).congr_deriv (by dsimp [F']; ring)
private lemma oscCharPerturb_derivs_and_bounds (k : ℕ) (t : ℝ) :
    HasDerivAt (oscCharPerturb k) (oscCharDeriv1 k t) t ∧
      HasDerivAt (oscCharDeriv1 k) (oscCharDeriv2 k t) t ∧
      ‖oscCharPerturb k t‖ ≤ 2 * Real.pi * oscAmp ∧
      ‖oscCharPerturb k t‖ ≤ 2 * Real.pi * oscAmp * |t| / (oscFreq k : ℝ) ∧
      ‖oscCharDeriv1 k t‖ ≤ (1 / 1000 : ℝ) * (1 + |t|) ∧
      ‖oscCharDeriv2 k t‖ ≤ (1 / 100 : ℝ) * (1 + |t|) := by
  have hosc : 0 < oscAmp := by unfold oscAmp; positivity
  have hd1 := hasDerivAt_intervalIntegral_exp_mul (oscLeft k) (oscRight k)
    (c := fun u : ℝ ↦ (oscCos k u : ℂ)) (by unfold oscCos; fun_prop) t
  have hd2 := hasDerivAt_intervalIntegral_exp_mul (oscLeft k) (oscRight k)
    (c := fun u : ℝ ↦ (Complex.I * (u : ℂ)) * (oscCos k u : ℂ)) (by unfold oscCos; fun_prop) t
  have hb0 : ‖oscCharPerturb k t‖ ≤ 2 * Real.pi * oscAmp := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := oscLeft k) (b := oscRight k) (C := oscAmp)
      (f := fun u ↦ Complex.exp (↑t * ↑u * Complex.I) * (oscCos k u : ℂ)) fun u _ ↦ by
        rw [norm_mul, norm_exp_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, oscCos,
          abs_mul, abs_of_nonneg hosc.le]
        exact mul_le_of_le_one_right hosc.le (Real.abs_cos_le_one _)
    simpa [oscCharPerturb, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_comm] using h
  have hb0_f : ‖oscCharPerturb k t‖ ≤ 2 * Real.pi * oscAmp * |t| / (oscFreq k : ℝ) := by
    have h := norm_intervalIntegral_exp_mul_cos_oscFreq_le k t (q := fun _ ↦ (oscAmp : ℂ))
      (q' := fun _ ↦ 0) (M := oscAmp * |t|) continuous_const continuous_const
      (fun _ ↦ hasDerivAt_const _ _) (by positivity) fun _ _ ↦ by
        rw [norm_zero, zero_add, Complex.norm_real, Real.norm_of_nonneg hosc.le, mul_comm]
    simpa [oscCharPerturb, oscCos, Complex.ofReal_mul, mul_assoc] using h
  set R : ℝ := 2 * Real.pi * (k + 2)
  have hR2 : 2 ≤ R := by dsimp [R]; nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]
  have hu_m {u : ℝ} (hu : u ∈ oscIcc k) : 0 ≤ u ∧ u ≤ R :=
    ⟨le_trans (by dsimp [oscLeft]; positivity) hu.1,
      by dsimp [oscIcc, oscLeft, oscRight, R] at hu ⊢; linarith [hu.2]⟩
  have hb1 : ‖oscCharDeriv1 k t‖ ≤ (1 / 1000 : ℝ) * (1 + |t|) := by
    have h := norm_intervalIntegral_exp_mul_cos_oscFreq_le k t
      (q := fun u ↦ ((oscAmp : ℂ) * Complex.I) * (u : ℂ))
      (q' := fun _ ↦ (oscAmp : ℂ) * Complex.I) (M := oscAmp * R * (1 + |t|))
      (by fun_prop) continuous_const
      (fun u ↦ ((hasDerivAt_id' u).ofReal_comp.const_mul _).congr_deriv (mul_one _))
      (by positivity) fun u hu ↦ by
        obtain ⟨hu0, huR⟩ := hu_m hu
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hosc.le, Complex.norm_I,
          mul_one, Real.norm_of_nonneg hu0]
        nlinarith [hR2, abs_nonneg t, mul_le_mul_of_nonneg_left huR (abs_nonneg t)]
    have heq : oscCharDeriv1 k t = ∫ u in (oscLeft k)..(oscRight k),
        Complex.exp (↑t * ↑u * Complex.I) *
          ((((oscAmp : ℂ) * Complex.I) * (u : ℂ)) * (Real.cos ((oscFreq k : ℝ) * u) : ℂ)) :=
      intervalIntegral.integral_congr fun u _ ↦ by simp only [oscCos, Complex.ofReal_mul]; ring
    rw [heq]; refine h.trans ?_
    have hk1 : (1 : ℝ) ≤ (k + 2 : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
      nlinarith
    have hdiv : 2 * Real.pi * (oscAmp * R * (1 + |t|)) / (oscFreq k : ℝ) ≤
        oscAmp * (2 * Real.pi) ^ 2 * (1 + |t|) := by
      dsimp [R, oscFreq]; push_cast; rw [div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left hk1 (mul_nonneg (mul_nonneg hosc.le
        (sq_nonneg (2 * Real.pi))) (mul_nonneg (by positivity : 0 ≤ (k + 2 : ℝ))
          (by positivity : 0 ≤ 1 + |t|)))]
    have h64 : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    exact hdiv.trans (by unfold oscAmp; nlinarith [abs_nonneg t])
  have hb2 : ‖oscCharDeriv2 k t‖ ≤ (1 / 100 : ℝ) * (1 + |t|) := by
    have h := norm_intervalIntegral_exp_mul_cos_oscFreq_le k t
      (q := fun u ↦ -(oscAmp : ℂ) * (u : ℂ) ^ 2)
      (q' := fun u ↦ -(oscAmp : ℂ) * (2 * (u : ℂ))) (M := oscAmp * R ^ 2 * (1 + |t|))
      (by fun_prop) (by fun_prop)
      (fun u ↦ (((hasDerivAt_id' u).ofReal_comp.pow 2).const_mul (-(oscAmp : ℂ))).congr_deriv
        (by push_cast; ring)) (by positivity) fun u hu ↦ by
        obtain ⟨hu0, huR⟩ := hu_m hu
        simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hosc.le,
          Complex.norm_ofNat, Real.norm_of_nonneg hu0, norm_pow]
        have hu2R : u ^ 2 ≤ R ^ 2 := by nlinarith
        have h2u : 2 * u ≤ R ^ 2 := by nlinarith
        have h1 : 2 * u + |t| * u ^ 2 ≤ R ^ 2 * (1 + |t|) := by
          nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left hu2R (abs_nonneg t)]
        exact (by ring : oscAmp * (2 * u) + |t| * (oscAmp * u ^ 2) =
          oscAmp * (2 * u + |t| * u ^ 2)).trans_le
          ((mul_le_mul_of_nonneg_left h1 hosc.le).trans_eq (by ring))
    have heq : oscCharDeriv2 k t = ∫ u in (oscLeft k)..(oscRight k),
        Complex.exp (↑t * ↑u * Complex.I) *
          ((-(oscAmp : ℂ) * (u : ℂ) ^ 2) * (Real.cos ((oscFreq k : ℝ) * u) : ℂ)) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        simp only [oscCos, Complex.ofReal_mul]
        linear_combination (Complex.exp (↑t * ↑u * Complex.I) * (oscAmp : ℂ) * (u : ℂ) ^ 2 *
          (Real.cos ((oscFreq k : ℝ) * u) : ℂ)) * Complex.I_mul_I
    rw [heq]; refine h.trans ?_
    have hk1 : (1 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 1 (k + 1)
    have hdiv : 2 * Real.pi * (oscAmp * R ^ 2 * (1 + |t|)) / (oscFreq k : ℝ) ≤
        oscAmp * (2 * Real.pi) ^ 3 * (1 + |t|) := by
      dsimp [R, oscFreq]; push_cast; rw [div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left hk1 (mul_nonneg (mul_nonneg hosc.le
        (by positivity : 0 ≤ (2 * Real.pi) ^ 3)) (mul_nonneg (sq_nonneg (k + 2 : ℝ))
          (by positivity : 0 ≤ 1 + |t|)))]
    have h512 : (2 * Real.pi) ^ 3 ≤ 512 := by
      have : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      nlinarith [sq_nonneg (2 * Real.pi), Real.pi_pos]
    exact hdiv.trans (by unfold oscAmp; nlinarith [abs_nonneg t])
  exact ⟨hd1, hd2, hb0, hb0_f, hb1, hb2⟩
private noncomputable def oscCharTarget (k : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-((|t| : ℝ) : ℂ) + oscCharPerturb k t)
private noncomputable def oscScaledChar (k : ℕ) (s : ℝ) : ℂ := oscCharTarget k (2 * Real.pi * s)
private noncomputable def oscPdf (k : ℕ) (x : ℝ) : ℝ := (𝓕 (oscScaledChar k) x).re
private lemma continuous_and_integrable_oscCharTarget_mul (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun s ↦ oscCharTarget k (c * s)) ∧
      Integrable (fun s ↦ oscCharTarget k (c * s)) volume := by
  have hcont_h : Continuous (oscCharPerturb k) :=
    continuous_iff_continuousAt.mpr fun t ↦ (oscCharPerturb_derivs_and_bounds k t).1.continuousAt
  have hcont : Continuous (fun s ↦ oscCharTarget k (c * s)) := by unfold oscCharTarget; fun_prop
  have hpos : IntegrableOn (fun s : ℝ ↦ Real.exp (-|c * s|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun s (hs : 0 < s) ↦ by dsimp only; rw [abs_of_pos (mul_pos hc hs), neg_mul])
      measurableSet_Ioi
  have hsub : Ici (0 : ℝ) ⊆ Ioi (-1) := fun s (hs : 0 ≤ s) ↦ show -1 < s by linarith
  have hIci : IntegrableOn (fun s : ℝ ↦ Real.exp (-|c * s|)) (Ici 0) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) (-1)).mono_set hsub).congr_fun
      (fun s (hs : 0 ≤ s) ↦ by dsimp only; rw [abs_of_nonneg (mul_nonneg hc.le hs), neg_mul])
      measurableSet_Ici
  have hneg : IntegrableOn (fun s : ℝ ↦ Real.exp (-|c * s|)) (Iic 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Iic]
    rw [← integrable_indicator_iff measurableSet_Ici] at hIci
    have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (g := (Ici (0 : ℝ)).indicator (fun s : ℝ ↦ Real.exp (-|c * s|)))
    refine (hm.mpr hIci).congr (ae_of_all _ fun s ↦ ?_); by_cases hs : s ≤ 0
    · rw [Function.comp_apply, indicator_of_mem (neg_nonneg.mpr hs), indicator_of_mem hs, mul_neg,
        abs_neg]
    · simp [hs, show ¬ (0 ≤ -s) by linarith]
  have hint_abs : Integrable (fun s : ℝ ↦ Real.exp (-|c * s|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hneg.union hpos
  refine ⟨hcont, (hint_abs.const_mul (Real.exp 1)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)⟩
  rw [oscCharTarget, Complex.norm_exp, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    ← Real.exp_add, Real.exp_le_exp]
  have hb := (oscCharPerturb_derivs_and_bounds k (c * s)).2.2.1
  have h1 : 2 * Real.pi * oscAmp ≤ 1 := by unfold oscAmp; linarith [Real.pi_lt_four]
  linarith [Complex.re_le_norm (oscCharPerturb k (c * s))]
private lemma integral_Ioi_sq_add_one_mul_exp_neg :
    ∫ t in Ioi (0 : ℝ), (t ^ 2 + 1) * Real.exp (-t) = 3 := by
  let B : ℝ → ℝ := fun t ↦ -(t ^ 2 + 2 * t + 3) * Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt B ((t ^ 2 + 1) * Real.exp (-t)) t :=
    ((((hasDerivAt_pow 2 t).add ((hasDerivAt_id' t).const_mul 2)).add_const 3).neg.mul
      ((hasDerivAt_id' t).neg.exp)).congr_deriv (by simp only [Pi.neg_apply, Pi.add_apply]; ring)
  have ht : Tendsto B atTop (nhds 0) := by
    have hsum0 : Tendsto (fun t : ℝ ↦ -(t ^ 2 * Real.exp (-t) + 2 * (t * Real.exp (-t)) +
        3 * Real.exp (-t))) atTop (nhds 0) := by
      simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 3)).neg
    exact hsum0.congr fun t ↦ by dsimp [B]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t)
    (integrableOn_sq_add_const_mul_exp_neg 1) ht]; simp [B]
private lemma oscPdf_properties (k : ℕ) : (∀ x, (𝓕 (oscScaledChar k) x).im = 0) ∧
    (∀ x, 1 / (2 * Real.pi * (1 + x ^ 2)) ≤ oscPdf k x ∧
      oscPdf k x ≤ 3 / (2 * Real.pi * (1 + x ^ 2))) ∧
    Continuous (oscPdf k) ∧ Integrable (oscPdf k) volume ∧ ∀ t : ℝ,
      ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) * (oscPdf k x : ℂ) = oscCharTarget k t := by
  obtain ⟨hcont_1, hint_1⟩ := continuous_and_integrable_oscCharTarget_mul k zero_lt_one
  have hint_f : Integrable (oscCharTarget k) volume := by simpa using hint_1
  obtain ⟨hcont_sc, hint_sc⟩ := continuous_and_integrable_oscCharTarget_mul k
    (by positivity : 0 < 2 * Real.pi)
  let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hconj_f (t : ℝ) : oscCharTarget k (-t) = conjCLM (oscCharTarget k t) := by
    have hconj_h : oscCharPerturb k (-t) = conjCLM (oscCharPerturb k t) := by
      let fi : ℝ → ℂ := fun u ↦ Complex.exp (↑t * ↑u * Complex.I) * (oscCos k u : ℂ)
      have hfi : IntervalIntegrable fi volume (oscLeft k) (oscRight k) :=
        Continuous.intervalIntegrable (by unfold fi oscCos; fun_prop) _ _
      rw [oscCharPerturb, oscCharPerturb, ← conjCLM.intervalIntegral_comp_comm hfi]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_; change _ = (starRingEnd ℂ) (fi u)
      dsimp [fi]; rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]; congr 2
      simp [Complex.conj_ofReal]
    change oscCharTarget k (-t) = (starRingEnd ℂ) (oscCharTarget k t)
    rw [show conjCLM (oscCharPerturb k t) = (starRingEnd ℂ) (oscCharPerturb k t) from rfl]
      at hconj_h
    rw [oscCharTarget, oscCharTarget, abs_neg, hconj_h, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hF_eq (x : ℝ) : 𝓕 (oscScaledChar k) x = ((Real.pi⁻¹ *
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(↑t * ↑x * Complex.I)) *
        oscCharTarget k t).re : ℝ) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    let H : ℝ → ℂ := fun t ↦ Complex.exp (-(↑t * ↑x * Complex.I)) * oscCharTarget k t
    have hsub : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) • oscScaledChar k v) =
        |(2 * Real.pi : ℝ)⁻¹| • ∫ t : ℝ, H t :=
      (integral_congr_ae (ae_of_all _ fun v ↦ by
        dsimp [H, oscScaledChar]; congr 2; push_cast; ring)).trans
        (Measure.integral_comp_mul_left H (2 * Real.pi))
    have hH_int : Integrable H volume := by
      have hcont_H : Continuous H := by
        have : Continuous (oscCharTarget k) := by simpa using hcont_1
        unfold H; fun_prop
      refine hint_f.mono hcont_H.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      dsimp [H]; rw [norm_mul, show -(↑t * ↑x * Complex.I) = ↑(-t) * ↑x * Complex.I by
        push_cast; ring, norm_exp_mul_I, one_mul]
    have hH_symm (t : ℝ) : H (-t) = conjCLM (H t) := by
      change H (-t) = (starRingEnd ℂ) (H t); dsimp [H]
      rw [hconj_f, show conjCLM (oscCharTarget k t) =
        (starRingEnd ℂ) (oscCharTarget k t) from rfl, map_mul, ← Complex.exp_conj]
      congr 2; simp [Complex.conj_ofReal]
    have hIic : ∫ t in (Ioi (0 : ℝ))ᶜ, H t = conjCLM (∫ t in Ioi (0 : ℝ), H t) := by
      rw [compl_Ioi, integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_neg_eq_self (fun t ↦ (Iio (0 : ℝ)).indicator H t) volume]
      have hind : (fun t ↦ (Iio (0 : ℝ)).indicator H (-t)) =
          (Ioi (0 : ℝ)).indicator (fun t ↦ conjCLM (H t)) := funext fun t ↦ by
        by_cases ht : 0 < t
        · rw [indicator_of_mem (neg_lt_zero.mpr ht), indicator_of_mem ht, hH_symm]
        · rw [indicator_of_notMem (by simp [ht]), indicator_of_notMem ht]
      rw [hind, integral_indicator measurableSet_Ioi,
        conjCLM.integral_comp_comm hH_int.integrableOn]
    rw [hsub, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hH_int, hIic,
      abs_of_pos (by positivity : 0 < (2 * Real.pi : ℝ)⁻¹), Complex.real_smul]
    set z : ℂ := ∫ t in Ioi (0 : ℝ), H t; have hz : z + conjCLM z = ((2 * z.re : ℝ) : ℂ) := by
      change z + (starRingEnd ℂ) z = _; apply Complex.ext <;> simp; ring
    rw [hz]; push_cast; field_simp [Real.pi_ne_zero]
  have him_zero (x : ℝ) : (𝓕 (oscScaledChar k) x).im = 0 := by rw [hF_eq x, Complex.ofReal_im]
  have hbnds (x : ℝ) : 1 / (2 * Real.pi * (1 + x ^ 2)) ≤ oscPdf k x ∧
      oscPdf k x ≤ 3 / (2 * Real.pi * (1 + x ^ 2)) := by
    set α : ℂ := 1 + Complex.I * (x : ℂ)
    have hα_sq : Complex.normSq α = 1 + x ^ 2 := by simp [α, Complex.normSq_apply]; ring
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      have : Complex.normSq α = 0 := by rw [h0, map_zero]
      nlinarith [sq_nonneg x]
    have hα_re : (1 / α).re = 1 / (1 + x ^ 2) := by rw [one_div, Complex.inv_re, hα_sq]; simp [α]
    have hα2 : ‖(1 / α ^ 2 : ℂ)‖ = 1 / (1 + x ^ 2) := by
      rw [one_div, norm_inv, norm_pow, ← Complex.normSq_eq_norm_sq, hα_sq, one_div]
    let gk : ℝ → ℂ := fun t ↦ Complex.exp (oscCharPerturb k t)
    let gk1 : ℝ → ℂ := fun t ↦ oscCharDeriv1 k t * gk t
    let gk2 : ℝ → ℂ := fun t ↦ (oscCharDeriv2 k t + oscCharDeriv1 k t ^ 2) * gk t
    have hgk_n (t : ℝ) : ‖gk t‖ ≤ 3 := by
      dsimp [gk]; rw [Complex.norm_exp]
      have hb := (oscCharPerturb_derivs_and_bounds k t).2.2.1
      have h1 : 2 * Real.pi * oscAmp ≤ 1 := by unfold oscAmp; linarith [Real.pi_lt_four]
      linarith [Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hb.trans h1)),
        Real.exp_one_lt_three]
    have hgk_d1 (t : ℝ) : HasDerivAt gk (gk1 t) t :=
      (oscCharPerturb_derivs_and_bounds k t).1.cexp.congr_deriv (by dsimp [gk, gk1]; ring)
    have hgk_d2 (t : ℝ) : HasDerivAt gk1 (gk2 t) t :=
      ((oscCharPerturb_derivs_and_bounds k t).2.1.mul (hgk_d1 t)).congr_deriv
        (by dsimp [gk1, gk2]; ring)
    let A : ℝ → ℂ := fun t ↦ -Complex.exp (-α * ↑t) * (gk t / α + gk1 t / α ^ 2)
    let f0 : ℝ → ℂ := fun t ↦ Complex.exp (-α * ↑t) * gk t
    let f2 : ℝ → ℂ := fun t ↦ (1 / α ^ 2) * (Complex.exp (-α * ↑t) * gk2 t)
    have hexp_n (t : ℝ) : ‖Complex.exp (-α * ↑t)‖ = Real.exp (-t) := by
      rw [Complex.norm_exp]; congr 1; simp [α]
    have hA_d (t : ℝ) : HasDerivAt A (f0 t - f2 t) t := by
      have he := (((hasDerivAt_id' t).ofReal_comp.const_mul (-α)).cexp).neg.congr_deriv
        (by push_cast; ring : _ = α * Complex.exp (-α * ↑t))
      exact (he.mul (((hgk_d1 t).div_const α).add ((hgk_d2 t).div_const (α ^ 2)))).congr_deriv
        (by dsimp [f0, f2]; field_simp [hα_ne]; ring)
    have hA_t : Tendsto A atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦
        (3 * ‖α⁻¹‖ + (3 / 1000) * ‖(α ^ 2)⁻¹‖) * Real.exp (-t) +
          (3 / 1000) * ‖(α ^ 2)⁻¹‖ * (t * Real.exp (-t))) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp [A]; rw [norm_mul, norm_neg, hexp_n]; have hs : ‖gk t / α + gk1 t / α ^ 2‖ ≤
            3 * ‖α⁻¹‖ + (3 / 1000) * (1 + t) * ‖(α ^ 2)⁻¹‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul]
          have h1 : ‖gk1 t‖ ≤ (3 / 1000) * (1 + t) := by
            dsimp [gk1]; rw [norm_mul]
            have hb1 := (oscCharPerturb_derivs_and_bounds k t).2.2.2.2.1
            rw [abs_of_nonneg ht] at hb1
            nlinarith [hb1, hgk_n t, norm_nonneg (oscCharDeriv1 k t)]
          exact add_le_add (mul_le_mul_of_nonneg_right (hgk_n t) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq (by ring)
      · have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
        have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simpa using (h0.const_mul _).add (h1.const_mul _)
    have hf0_i : IntegrableOn f0 (Ioi 0) volume := by
      have hcg : Continuous gk := continuous_iff_continuousAt.mpr fun t ↦ (hgk_d1 t).continuousAt
      refine ((integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul 3).mono'
        (by unfold f0; fun_prop : Continuous f0).aestronglyMeasurable.restrict
        (ae_of_all _ fun t ↦ ?_)
      dsimp [f0]; rw [norm_mul, hexp_n, neg_one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgk_n t) (by positivity)
    have hgk2_le {t : ℝ} (ht : 0 ≤ t) : ‖gk2 t‖ ≤ (1 / 10 : ℝ) * (t ^ 2 + 1) := by
      obtain ⟨_, _, _, _, hb1, hb2⟩ := oscCharPerturb_derivs_and_bounds k t
      rw [abs_of_nonneg ht] at hb1 hb2; dsimp [gk2]; rw [norm_mul]
      have hs : ‖oscCharDeriv2 k t + oscCharDeriv1 k t ^ 2‖ ≤
          (1 / 100) * (1 + t) + (1 / 1000) ^ 2 * (1 + t) ^ 2 := (norm_add_le _ _).trans
        (add_le_add hb2 (by rw [norm_pow]; nlinarith [norm_nonneg (oscCharDeriv1 k t)]))
      nlinarith [hgk_n t, norm_nonneg (oscCharDeriv2 k t + oscCharDeriv1 k t ^ 2),
        sq_nonneg (t - 1)]
    have hexp_gk2_i :
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-α * ↑t) * gk2 t) (Ioi 0) volume := by
      have hcd2 : Continuous (oscCharDeriv2 k) := continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_intervalIntegral_exp_mul (oscLeft k) (oscRight k)
          (c := fun u : ℝ ↦ (Complex.I * (u : ℂ)) * ((Complex.I * (u : ℂ)) * (oscCos k u : ℂ)))
          (by unfold oscCos; fun_prop) t).continuousAt
      have hcd1 : Continuous (oscCharDeriv1 k) := continuous_iff_continuousAt.mpr fun t ↦
        (oscCharPerturb_derivs_and_bounds k t).2.1.continuousAt
      have hch : Continuous (oscCharPerturb k) := continuous_iff_continuousAt.mpr fun t ↦
        (oscCharPerturb_derivs_and_bounds k t).1.continuousAt
      refine ((integrableOn_sq_add_const_mul_exp_neg 1).const_mul (1 / 10)).mono'
        (by unfold gk2 gk; fun_prop : Continuous _).aestronglyMeasurable.restrict ?_
      rw [ae_restrict_iff' measurableSet_Ioi]; refine ae_of_all _ fun t (ht : 0 < t) ↦ ?_
      rw [norm_mul, hexp_n]; nlinarith [hgk2_le ht.le, Real.exp_pos (-t)]
    have hf2_i : IntegrableOn f2 (Ioi 0) volume := hexp_gk2_i.const_mul (1 / α ^ 2)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hA_d t) (hf0_i.sub hf2_i) hA_t
    have hA0 : 0 - A 0 = 1 / α + (1 / α ^ 2) * gk1 0 := by
      dsimp [A, gk, gk1]; rw [oscCharPerturb_zero, Complex.exp_zero]; simp; ring
    rw [hA0, integral_sub hf0_i hf2_i, show f2 = fun t ↦ (1 / α ^ 2) *
      (Complex.exp (-α * ↑t) * gk2 t) from rfl, integral_const_mul] at hftc
    have hf0_v : ∫ t in Ioi (0 : ℝ), f0 t =
        1 / α + (1 / α ^ 2) * (gk1 0 + ∫ t in Ioi (0 : ℝ), Complex.exp (-α * ↑t) * gk2 t) := by
      linear_combination hftc
    have hH_f0 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(↑t * ↑x * Complex.I)) * oscCharTarget k t =
        ∫ t in Ioi (0 : ℝ), f0 t :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        dsimp [oscCharTarget, f0, gk]
        rw [abs_of_pos ht, ← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [α]; ring
    set rem : ℂ := (1 / α ^ 2) * (gk1 0 + ∫ t in Ioi (0 : ℝ), Complex.exp (-α * ↑t) * gk2 t)
    have hgk1_0 : ‖gk1 0‖ ≤ 1 / 1000 := by
      dsimp [gk1, gk]; rw [oscCharPerturb_zero, Complex.exp_zero, mul_one]
      simpa using (oscCharPerturb_derivs_and_bounds k 0).2.2.2.2.1
    have hi_n : ‖∫ t in Ioi (0 : ℝ), Complex.exp (-α * ↑t) * gk2 t‖ ≤ 3 / 10 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-α * ↑t) * gk2 t‖ ≤
          ∫ t in Ioi (0 : ℝ), (1 / 10 : ℝ) * ((t ^ 2 + 1) * Real.exp (-t)) :=
        setIntegral_mono_on hexp_gk2_i.norm
          ((integrableOn_sq_add_const_mul_exp_neg 1).const_mul (1 / 10)) measurableSet_Ioi
          fun t (ht : 0 < t) ↦ by
            rw [norm_mul, hexp_n]; nlinarith [hgk2_le ht.le, Real.exp_pos (-t)]
      rw [integral_const_mul, integral_Ioi_sq_add_one_mul_exp_neg] at hle; linarith
    have hrem_re : |rem.re| ≤ (1 / 2 : ℝ) * (1 / (1 + x ^ 2)) := by
      refine (Complex.abs_re_le_norm rem).trans ?_; dsimp [rem]; rw [norm_mul, hα2]
      have hs : ‖gk1 0 + ∫ t in Ioi (0 : ℝ), Complex.exp (-α * ↑t) * gk2 t‖ ≤ 1 / 2 :=
        ((norm_add_le _ _).trans (add_le_add hgk1_0 hi_n)).trans (by norm_num)
      nlinarith [show 0 ≤ 1 / (1 + x ^ 2) by positivity]
    have hpdf_eq : oscPdf k x = Real.pi⁻¹ * (1 / (1 + x ^ 2) + rem.re) := by
      dsimp [oscPdf]; rw [hF_eq x, Complex.ofReal_re, hH_f0, hf0_v, Complex.add_re, hα_re]
    rw [abs_le] at hrem_re; rw [hpdf_eq]; have hpi_i : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
    refine ⟨(by field_simp [Real.pi_ne_zero] :
        1 / (2 * Real.pi * (1 + x ^ 2)) = Real.pi⁻¹ * ((1 / 2) * (1 / (1 + x ^ 2)))).trans_le
      (mul_le_mul_of_nonneg_left (by linarith [hrem_re.1]) hpi_i.le),
      (mul_le_mul_of_nonneg_left (by linarith [hrem_re.2] :
        1 / (1 + x ^ 2) + rem.re ≤ (3 / 2) * (1 / (1 + x ^ 2))) hpi_i.le).trans_eq
      (by field_simp [Real.pi_ne_zero])⟩
  have hcont_pdf : Continuous (oscPdf k) := Complex.continuous_re.comp
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint_sc)
  have hint_pdf : Integrable (oscPdf k) volume := by
    refine ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul (3 / 2)).mono'
      hcont_pdf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hx := hbnds x
    rw [Real.norm_of_nonneg (le_trans (by positivity) hx.1), cauchyPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, one_pow, mul_one]; refine hx.2.trans_eq ?_
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    have hx1 : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, h1x, hx1]; ring
  have hF_ofReal : 𝓕 (oscScaledChar k) = fun x ↦ (oscPdf k x : ℂ) :=
    funext fun x ↦ Complex.ext rfl (him_zero x)
  have hint_Fsc : Integrable (𝓕 (oscScaledChar k)) volume := hF_ofReal ▸ hint_pdf.ofReal
  have hinv := Continuous.fourierInv_fourier_eq (f := oscScaledChar k) hcont_sc hint_sc hint_Fsc
  refine ⟨him_zero, hbnds, hcont_pdf, hint_pdf, fun t ↦ ?_⟩
  have hval := congr_fun hinv (t / (2 * Real.pi))
  rw [hF_ofReal, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hval
  have hlhs : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * -(t / (2 * Real.pi))) * Complex.I) •
      (oscPdf k v : ℂ)) = ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) * (oscPdf k x : ℂ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul]; congr 1; congr 1
      rw [show -2 * Real.pi * x * -(t / (2 * Real.pi)) = t * x by field_simp [Real.pi_ne_zero]]
      push_cast; ring)
  have hrhs : oscScaledChar k (t / (2 * Real.pi)) = oscCharTarget k t := by
    dsimp [oscScaledChar]; congr 1; field_simp [Real.pi_ne_zero]
  exact hlhs.symm.trans (hval.trans hrhs)
private noncomputable def oscMeasure (k : ℕ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (oscPdf k x))
private noncomputable def oscCauchyCdf (k : ℕ) (x : ℝ) : ℝ := cdf (oscMeasure k) x
private lemma isProbabilityMeasure_oscMeasure (k : ℕ) : IsProbabilityMeasure (oscMeasure k) := by
  obtain ⟨_, hbnds, _, hint, hfour⟩ := oscPdf_properties k
  have hnn (x : ℝ) : 0 ≤ oscPdf k x := le_trans (by positivity) (hbnds x).1
  refine ⟨?_⟩; rw [oscMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  have h0 := hfour 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, oscCharTarget, abs_zero,
    neg_zero, zero_add, oscCharPerturb_zero] at h0
  rw [Complex.ofReal_injective ((integral_complex_ofReal (f := oscPdf k)).symm.trans h0),
    ENNReal.ofReal_one]
private lemma hasQIDSpectralPair_oscCauchyCdf (k : ℕ) :
    HasQIDSpectralPair 1 (oscCauchyCdf k) (oscDrift k) (oscSpectralG k) := by
  let _ := isProbabilityMeasure_oscMeasure k
  obtain ⟨_, hbnds, hcont, _, hfour⟩ := oscPdf_properties k
  have hnn (x : ℝ) : 0 ≤ oscPdf k x := le_trans (by positivity) (hbnds x).1
  refine ⟨zero_lt_one, isCdf_cdf (oscMeasure k), (zolotarevExponent_oscSpectralG k 0).1,
    fun t ↦ ?_⟩
  rw [show oscCauchyCdf k = fun x ↦ cdf (oscMeasure k) x from rfl,
    charFunCdf_eq_charFun (isCdf_cdf (oscMeasure k)), cdfProbabilityMeasure_cdf_eq,
    charFun_apply_real, oscMeasure, integral_withDensity_eq_integral_toReal_smul
      hcont.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    (zolotarevExponent_oscSpectralG k t).2, ← oscCharTarget, ← hfour t]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hnn x), Complex.real_smul]; ring)

/-! ### Part 3C: Calibrated unit negative variation and counterexample to literal Theorem 4 -/

private noncomputable def oscBump (m : ℕ) (x : ℝ) : ℝ :=
  Real.sin (min Real.pi (max 0 (x - oscLeft (2 * m)))) * Real.cos ((oscFreq (2 * m) : ℝ) * x)
private noncomputable def oscTestFun (x : ℝ) : ℝ := oscBump ⌊x / (4 * Real.pi)⌋₊ x
private lemma oscBump_of_le {m : ℕ} {x : ℝ} (hx : x ≤ oscLeft (2 * m)) : oscBump m x = 0 := by
  rw [oscBump, max_eq_left (by linarith), min_eq_right Real.pi_pos.le, Real.sin_zero, zero_mul]
private lemma oscBump_of_ge {m : ℕ} {x : ℝ} (hx : oscLeft (2 * m) + Real.pi ≤ x) :
    oscBump m x = 0 := by
  rw [oscBump, max_eq_right (by linarith [Real.pi_pos]), min_eq_left (by linarith), Real.sin_pi,
    zero_mul]
private lemma continuous_and_bounded_oscTestFun :
    Continuous oscTestFun ∧ ∀ x : ℝ, |oscTestFun x| ≤ 1 := by
  have hb (x : ℝ) : |oscTestFun x| ≤ 1 := by
    rw [oscTestFun, oscBump, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  refine ⟨continuous_iff_continuousAt.mpr fun x₀ ↦ ?_, hb⟩
  have h4pi : 0 < 4 * Real.pi := by positivity
  rcases le_or_gt x₀ Real.pi with hx₀ | hx₀
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x₀).congr
      (Filter.eventually_of_mem (Iio_mem_nhds (by linarith [Real.pi_pos] : x₀ < 3 * Real.pi / 2))
        fun x hx ↦ (oscBump_of_le ?_).symm)
    dsimp [oscLeft]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) ⌊x / (4 * Real.pi)⌋₊,
      show x < 3 * Real.pi / 2 from hx]
  · set m : ℕ := ⌊x₀ / (4 * Real.pi)⌋₊
    have hm_b : (m : ℝ) * (4 * Real.pi) ≤ x₀ ∧ x₀ < ((m : ℝ) + 1) * (4 * Real.pi) :=
      ⟨(le_div_iff₀ h4pi).mp (Nat.floor_le (div_nonneg (by linarith [Real.pi_pos]) h4pi.le)),
        (div_lt_iff₀ h4pi).mp (Nat.lt_floor_add_one _)⟩
    rcases lt_or_ge ((m : ℝ) * (4 * Real.pi) + Real.pi) x₀ with hmid | hedge
    · refine (by unfold oscBump; fun_prop : Continuous (oscBump m)).continuousAt.congr
        (Filter.eventually_of_mem (Ioo_mem_nhds hmid hm_b.2) fun x hx ↦ ?_)
      have hnn : 0 ≤ x / (4 * Real.pi) :=
        div_nonneg (by nlinarith [hx.1, Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]) h4pi.le
      have hfl : ⌊x / (4 * Real.pi)⌋₊ = m := (Nat.floor_eq_iff hnn).mpr
        ⟨(le_div_iff₀ h4pi).mpr (by linarith [hx.1, Real.pi_pos]), (div_lt_iff₀ h4pi).mpr hx.2⟩
      simp [oscTestFun, hfl]
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x₀).congr
        (Filter.eventually_of_mem (Ioo_mem_nhds
          (by linarith [hm_b.1, Real.pi_pos] : (m : ℝ) * (4 * Real.pi) - Real.pi / 2 < x₀)
          (by linarith [Real.pi_pos] : x₀ < (m : ℝ) * (4 * Real.pi) + 3 * Real.pi / 2))
          fun x hx ↦ ?_)
      set j : ℕ := ⌊x / (4 * Real.pi)⌋₊; rcases lt_or_ge j m with hjm | hmj
      · have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjm
        exact (oscBump_of_ge (by dsimp [oscLeft]; push_cast; nlinarith [hx.1, Real.pi_pos])).symm
      · have hjm' : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
        exact (oscBump_of_le (by dsimp [oscLeft]; push_cast; nlinarith [hx.2, Real.pi_pos])).symm
private lemma stieltjesIntegralReal_oscSpectralG_sub_cauchyCdf_ge (k : ℕ) :
    oscAmp / 4 ≤ stieltjesIntegralReal (oscSpectralG (2 * k)) oscTestFun -
      stieltjesIntegralReal cauchyCdf oscTestFun := by
  obtain ⟨hcont_t, hb_t⟩ := continuous_and_bounded_oscTestFun
  obtain ⟨hm_w, hi_w⟩ := measurable_and_integrable_oscWeightDensity (2 * k)
  obtain ⟨hbv_c, _, _⟩ := bv_and_stieltjes_cumDensity hm_w hi_w
  have hint_t (W : ℝ → ℝ) : (signedStieltjesMeasure W).Integrable oscTestFun :=
    integrable_signedStieltjesMeasure_of_bound W hcont_t.aestronglyMeasurable 1
      fun x ↦ (Real.norm_eq_abs _).trans_le (hb_t x)
  rw [oscSpectralG, stieltjesIntegralReal_add_left
    (isRightContBVZeroAtBot_of_isCdf isCdf_cauchyCdf) hbv_c (hint_t _) (hint_t _),
    add_sub_cancel_left, stieltjesIntegralReal_cumDensity hm_w hi_w hcont_t.measurable 1 hb_t]
  set L := oscLeft (2 * k); set N := oscFreq (2 * k)
  have hL : L = 2 * Real.pi * (2 * (k : ℝ) + 1) := by dsimp [L, oscLeft]; push_cast; ring
  have hind : (fun u : ℝ ↦ oscWeightDensity (2 * k) u * oscTestFun u) =
      (Icc L (L + Real.pi)).indicator fun u ↦ (u ^ 2 / (1 + u ^ 2)) * oscAmp *
        Real.sin (u - L) * Real.cos ((N : ℝ) * u) ^ 2 := funext fun u ↦ by
    by_cases hu : u ∈ Icc L (L + 2 * Real.pi)
    · by_cases hu1 : u ≤ L + Real.pi
      · have h4pi : 0 < 4 * Real.pi := by positivity
        have hu_nn : 0 ≤ u := le_trans (by dsimp [L, oscLeft]; positivity) hu.1
        have hfl : ⌊u / (4 * Real.pi)⌋₊ = k := (Nat.floor_eq_iff (div_nonneg hu_nn h4pi.le)).mpr
          ⟨(le_div_iff₀ h4pi).mpr (by nlinarith [hu.1, Real.pi_pos, hL]),
            (div_lt_iff₀ h4pi).mpr (by nlinarith [hu1, Real.pi_pos, hL])⟩
        rw [indicator_of_mem (⟨hu.1, hu1⟩ : u ∈ Icc L (L + Real.pi)), oscWeightDensity,
          oscDensity, indicator_of_mem hu, oscTestFun, hfl, oscBump,
          max_eq_right (by dsimp [L] at hu; linarith [hu.1]),
          min_eq_right (by dsimp [L] at hu1; linarith), oscCos]; dsimp only [L, N]; ring
      · push Not at hu1; have htest0 : oscTestFun u = 0 := by
          dsimp [oscTestFun]; rcases le_or_gt (⌊u / (4 * Real.pi)⌋₊) k with hjk | hkj
          · have hjk' : (⌊u / (4 * Real.pi)⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
            exact oscBump_of_ge (by dsimp [oscLeft]; push_cast; nlinarith [hu1, Real.pi_pos, hL])
          · have hkj' : (k : ℝ) + 1 ≤ (⌊u / (4 * Real.pi)⌋₊ : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hkj
            exact oscBump_of_le (by dsimp [oscLeft]; push_cast; nlinarith [hu.2, Real.pi_pos, hL])
        rw [htest0, mul_zero,
          indicator_of_notMem fun h : u ∈ Icc L (L + Real.pi) ↦ not_le_of_gt hu1 h.2]
    · rw [oscWeightDensity, oscDensity, indicator_of_notMem hu, mul_zero, zero_mul,
        indicator_of_notMem fun h : u ∈ Icc L (L + Real.pi) ↦
          hu ⟨h.1, by linarith [h.2, Real.pi_pos]⟩]
  rw [hind, integral_indicator measurableSet_Icc]
  have hcont_lhs : Continuous (fun u : ℝ ↦
      (oscAmp / 2) * (Real.sin (u - L) * Real.cos ((N : ℝ) * u) ^ 2)) := by fun_prop
  have hcont_rhs : Continuous (fun u : ℝ ↦
      (u ^ 2 / (1 + u ^ 2)) * oscAmp * Real.sin (u - L) * Real.cos ((N : ℝ) * u) ^ 2) :=
    ((((continuous_pow 2).div (continuous_const.add (continuous_pow 2))
      fun u ↦ by change (1 : ℝ) + u ^ 2 ≠ 0; positivity).mul continuous_const).mul
      (Real.continuous_sin.comp (continuous_id.sub continuous_const))).mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
  refine le_trans ?_ (setIntegral_mono_on hcont_lhs.integrableOn_Icc hcont_rhs.integrableOn_Icc
    measurableSet_Icc fun u hu ↦ ?_)
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : L ≤ L + Real.pi),
      intervalIntegral.integral_const_mul]
    have hshift : (∫ u in L..(L + Real.pi), Real.sin (u - L) * Real.cos ((N : ℝ) * u) ^ 2) =
        ∫ v in (0 : ℝ)..Real.pi, Real.sin v * Real.cos ((N : ℝ) * v) ^ 2 := by
      have hc := intervalIntegral.integral_comp_sub_right
        (fun v ↦ Real.sin v * Real.cos ((N : ℝ) * v) ^ 2) L (a := L) (b := L + Real.pi)
      rw [sub_self, add_sub_cancel_left] at hc
      refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans hc; congr 2
      rw [show (N : ℝ) * u = (N : ℝ) * (u - L) + ((N * (2 * (2 * k) + 2) : ℕ) : ℝ) * Real.pi by
        dsimp [L, oscLeft]; push_cast; ring,
        show ((N * (2 * (2 * k) + 2) : ℕ) : ℝ) * Real.pi =
          ((N * (2 * k + 1) : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi]
    rw [hshift]; have hN_ge : 1 ≤ N := Nat.one_le_pow 3 (2 * k + 2) (by omega)
    let mN : ℕ := N - 1; have hmN : (N : ℝ) = (mN : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hN_ge).symm
    let a₁ : ℝ := 2 * (N : ℝ) + 1; let a₂ : ℝ := 2 * (N : ℝ) - 1
    have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
    have ha₂_1 : 1 ≤ a₂ := by dsimp [a₂]; rw [hmN]; linarith [Nat.cast_nonneg (α := ℝ) mN]
    have ha₂ : 0 < a₂ := by linarith
    let Φ : ℝ → ℝ := fun v ↦ -(1 / 2 : ℝ) * Real.cos v -
      (1 / (4 * a₁)) * Real.cos (a₁ * v) + (1 / (4 * a₂)) * Real.cos (a₂ * v)
    have hΦ (v : ℝ) : HasDerivAt Φ (Real.sin v * Real.cos ((N : ℝ) * v) ^ 2) v := by
      have hd1 : HasDerivAt (fun v : ℝ ↦ -(1 / 2 : ℝ) * Real.cos v) ((1 / 2) * Real.sin v) v :=
        ((Real.hasDerivAt_cos v).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
      have hd2 := ((((hasDerivAt_id' v).const_mul a₁).cos).const_mul (1 / (4 * a₁))).congr_deriv
        (by field_simp [ha₁.ne'] : _ = -(1 / 4 : ℝ) * Real.sin (a₁ * v))
      have hd3 := ((((hasDerivAt_id' v).const_mul a₂).cos).const_mul (1 / (4 * a₂))).congr_deriv
        (by field_simp [ha₂.ne'] : _ = -(1 / 4 : ℝ) * Real.sin (a₂ * v))
      refine ((hd1.sub hd2).add hd3).congr_deriv ?_
      have htr : Real.sin (a₁ * v) - Real.sin (a₂ * v) =
          2 * Real.sin v * (2 * Real.cos ((N : ℝ) * v) ^ 2 - 1) := by
        rw [show a₁ * v = 2 * ((N : ℝ) * v) + v by dsimp [a₁]; ring,
          show a₂ * v = 2 * ((N : ℝ) * v) - v by dsimp [a₂]; ring,
          Real.sin_add, Real.sin_sub, Real.cos_two_mul]; ring
      linarith [htr]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hΦ v)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcodd (m : ℕ) : Real.cos ((2 * (m : ℝ) + 1) * Real.pi) = -1 := by
      rw [show (2 * (m : ℝ) + 1) * Real.pi = Real.pi + (m : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hca1 : Real.cos (a₁ * Real.pi) = -1 := hcodd N
    have hca2 : Real.cos (a₂ * Real.pi) = -1 :=
      (show a₂ = 2 * (mN : ℝ) + 1 by dsimp [a₂]; rw [hmN]; ring) ▸ hcodd mN
    have hv : Φ Real.pi - Φ 0 = 1 + 2 * (1 / (4 * a₁)) - 2 * (1 / (4 * a₂)) := by
      simp only [Φ, Real.cos_pi, hca1, hca2, mul_zero, Real.cos_zero]; ring
    have hge : (1 / 2 : ℝ) ≤ Φ Real.pi - Φ 0 := by
      rw [hv]; linarith [show 0 ≤ 1 / (4 * a₁) by positivity,
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith : 4 ≤ 4 * a₂)]
    nlinarith [show (0 : ℝ) ≤ oscAmp by unfold oscAmp; positivity]
  · have hfrac := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)).mpr (by
      have : 6 ≤ L := by dsimp [L, oscLeft]; nlinarith [Real.pi_gt_three]
      have : 1 ≤ u := by linarith [hu.1]
      nlinarith : (1 / 2 : ℝ) * (1 + u ^ 2) ≤ u ^ 2)
    have hsin_nn : 0 ≤ Real.sin (u - L) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2])
    have hp_nn : 0 ≤ oscAmp * (Real.sin (u - L) * Real.cos ((N : ℝ) * u) ^ 2) :=
      mul_nonneg (by unfold oscAmp; positivity) (mul_nonneg hsin_nn (sq_nonneg _))
    convert mul_le_mul_of_nonneg_right hfrac hp_nn using 1 <;> ring
private lemma hasQIDSpectralPair_convCdf {τ : ℝ} {F₁ F₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ} {G₁ G₂ : ℝ → ℝ}
    (h₁ : HasQIDSpectralPair τ F₁ γ₁ G₁) (h₂ : HasQIDSpectralPair τ F₂ γ₂ G₂) :
    HasQIDSpectralPair τ (convCdf F₁ F₂) (γ₁ + γ₂) (G₁ + G₂) := by
  refine ⟨h₁.pos_tau, isCdf_convCdf h₁.isCdf h₂.isCdf, h₁.bv_spectral.add h₂.bv_spectral,
    fun t ↦ ?_⟩
  have hzk (W : ℝ → ℝ) : (signedStieltjesMeasure W).Integrable (zolotarevKernel t τ) :=
    integrable_signedStieltjesMeasure_of_bound W
      (continuous_zolotarevKernel h₁.pos_tau t).aestronglyMeasurable
      (2 * max |t| τ * |t| + 2 + |t| / τ) (norm_zolotarevKernel_le h₁.pos_tau t)
  rw [charFunCdf_convCdf h₁.isCdf h₂.isCdf t, h₁.charFunCdf_eq t, h₂.charFunCdf_eq t,
    ← Complex.exp_add]; congr 1; simp only [zolotarevExponent_def,
    stieltjesIntegral_add_left h₁.bv_spectral h₂.bv_spectral (hzk _) (hzk _)]; push_cast; ring
private lemma hasQIDSpectralPair_convPowCdf {τ : ℝ} {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (h : HasQIDSpectralPair τ F γ G) (K : ℕ) :
    HasQIDSpectralPair τ (convPowCdf F K) ((K : ℝ) * γ) (fun x ↦ (K : ℝ) * G x) := by
  refine ⟨h.pos_tau, isCdf_convPowCdf h.isCdf K, h.bv_spectral.const_mul (K : ℝ), fun t ↦ ?_⟩
  have hzk : (signedStieltjesMeasure G).Integrable (zolotarevKernel t τ) :=
    integrable_signedStieltjesMeasure_of_bound G
      (continuous_zolotarevKernel h.pos_tau t).aestronglyMeasurable
      (2 * max |t| τ * |t| + 2 + |t| / τ) (norm_zolotarevKernel_le h.pos_tau t)
  rw [charFunCdf_convPowCdf h.isCdf K t, h.charFunCdf_eq t, ← Complex.exp_nat_mul,
    zolotarevExponent_def, zolotarevExponent_def,
    stieltjesIntegral_const_mul_left h.bv_spectral (K : ℝ) hzk]; congr 1; push_cast; ring
private lemma exists_calibrated_bernoulli_param : ∃ a₀ ∈ Ioo (0 : ℝ) (1 / 3),
    25 * totalVariationReal (hahnJordanNeg (bernoulliSpectralG a₀)) = 1 := by
  let s : Set ℝ := Icc 0 (1 / 3); let f : ℕ → ℝ → ℝ := fun k a ↦ max (-bernoulliAtomWeight a k) 0
  have hg_c (k : ℕ) :
      Continuous (fun a : ℝ ↦ max (-bernoulliAtomWeight (min a (1 / 3)) k) 0) := by
    simp only [bernoulliAtomWeight_def]
    have hdiv : Continuous (fun a : ℝ ↦ min a (1 / 3) / (1 - min a (1 / 3))) :=
      (continuous_id.min continuous_const).div
        (continuous_const.sub (continuous_id.min continuous_const))
        fun a ↦ by linarith [min_le_right a (1 / 3)]
    exact (((continuous_const.mul ((hdiv.pow (k + 1)).div_const _)).mul
      continuous_const).neg).max continuous_const
  have hf_c (k : ℕ) : ContinuousOn (f k) s :=
    (hg_c k).continuousOn.congr fun a ha ↦ by dsimp [f]; rw [min_eq_left ha.2]
  have hf_b (k : ℕ) (a : ℝ) (ha : a ∈ s) : ‖f k a‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    have hr0 : 0 ≤ a / (1 - a) := div_nonneg ha.1 (by linarith [ha.2])
    have hrh : a / (1 - a) ≤ 1 / 2 := (div_le_iff₀ (by linarith [ha.2])).mpr (by linarith [ha.2])
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans ((abs_bernoulliAtomWeight_le ha.1 (by linarith [ha.2])
      k).trans ((div_le_self (pow_nonneg hr0 _) hk1).trans (pow_le_pow_left₀ hr0 hrh (k + 1)))))
      (by positivity)
  have hu_s : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  let S : ℝ → ℝ := fun a ↦ 25 * ∑' k : ℕ, f k a
  have hS_c : ContinuousOn S s := continuousOn_const.mul (continuousOn_tsum hf_c hu_s hf_b)
  have hS0 : S 0 = 0 := by simp [S, f, bernoulliAtomWeight_def]
  have hS3 : 1 < S (1 / 3) := by
    have hfs := Summable.of_norm_bounded hu_s fun k ↦ hf_b k (1 / 3) ⟨by norm_num, by norm_num⟩
    have hge1 : f 1 (1 / 3) ≤ ∑' k : ℕ, f k (1 / 3) := hfs.le_tsum 1 fun _ _ ↦ le_max_right _ _
    have hf1 : f 1 (1 / 3) = 1 / 10 := by
      dsimp only [f]; rw [bernoulliAtomWeight_def]; push_cast; rw [max_eq_left (by norm_num)]
      norm_num
    rw [hf1] at hge1; dsimp only [S]; linarith
  obtain ⟨a₀, ha₀_m, ha₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) hS_c
    ⟨by rw [hS0]; norm_num, hS3.le⟩
  have ha₀_Ioo : a₀ ∈ Ioo (0 : ℝ) (1 / 3) :=
    ⟨lt_of_le_of_ne ha₀_m.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne ha₀_m.2 (fun h ↦ by subst h; linarith)⟩
  dsimp only [S, f] at ha₀_eq
  rw [← totalVariationReal_hahnJordanNeg_bernoulliSpectralG ⟨ha₀_Ioo.1, by linarith [ha₀_Ioo.2]⟩]
    at ha₀_eq; exact ⟨a₀, ha₀_Ioo, ha₀_eq⟩
private lemma hahnJordanNeg_add_bernoulliScale {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) (1 / 2))
    {W d : ℝ → ℝ} (hW : IsRightContBVZeroAtBot W) (hd_meas : Measurable d)
    (hd_int : Integrable d volume) (hW_sm : signedStieltjesMeasure W = volume.withDensityᵥ d)
    (x : ℝ) : hahnJordanNeg (W + fun y ↦ 25 * bernoulliSpectralG a₀ y) x =
      25 * hahnJordanNeg (bernoulliSpectralG a₀) x +
        (volume.withDensity fun u ↦ ENNReal.ofReal (-d u)).real (Iic x) := by
  let G_disc : ℝ → ℝ := fun y ↦ 25 * bernoulliSpectralG a₀ y
  have hbv_b := (hasQIDSpectralPair_bernoulliCdf ha₀).bv_spectral
  obtain ⟨_, _, _, hjd_b⟩ := toJordanDecomposition_bernoulliSpectralG ha₀
  let t : SignedMeasure ℝ := signedStieltjesMeasure G_disc
  have ht_jd : t.toJordanDecomposition =
      (25 : ℝ) • (signedStieltjesMeasure (bernoulliSpectralG a₀)).toJordanDecomposition := by
    dsimp [t, G_disc]
    rw [signedStieltjesMeasure_const_mul hbv_b 25, SignedMeasure.toJordanDecomposition_smul_real]
  have ht_pos : t.toJordanDecomposition.posPart = ((25 : ℝ).toNNReal) •
      bernoulliDiracMeasure (fun k ↦ max (bernoulliAtomWeight a₀ k) 0) := by
    rw [ht_jd, JordanDecomposition.real_smul_posPart_nonneg _ (25 : ℝ) (by norm_num), hjd_b]
  have ht_neg : t.toJordanDecomposition.negPart = ((25 : ℝ).toNNReal) •
      bernoulliDiracMeasure (fun k ↦ max (-bernoulliAtomWeight a₀ k) 0) := by
    rw [ht_jd, JordanDecomposition.real_smul_negPart_nonneg _ (25 : ℝ) (by norm_num), hjd_b]
  have ht_sing : t ⟂ᵥ volume.toENNRealVectorMeasure := by
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      SignedMeasure.totalVariation_mutuallySingular_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    let Satoms : Set ℝ := range fun k : ℕ ↦ (k + 1 : ℝ)
    have hSm : MeasurableSet Satoms := (countable_range _).measurableSet
    have hv0 : volume Satoms = 0 := (countable_range _).measure_zero volume
    have hdc (w : ℕ → ℝ) : bernoulliDiracMeasure w Satomsᶜ = 0 := by
      rw [Measure.sum_apply _ hSm.compl, tsum_eq_zero_iff]; intro k
      rw [smul_apply, Measure.dirac_apply' _ hSm.compl,
        indicator_of_notMem (notMem_compl_iff.mpr (⟨k, rfl⟩ : (k + 1 : ℝ) ∈ Satoms)), smul_zero]
    exact ⟨⟨Satomsᶜ, hSm.compl, by rw [ht_pos, smul_apply, hdc, smul_zero], by simpa using hv0⟩,
      ⟨Satomsᶜ, hSm.compl, by rw [ht_neg, smul_apply, hdc, smul_zero], by simpa using hv0⟩⟩
  have hadd : signedStieltjesMeasure (W + G_disc) = t + volume.withDensityᵥ d := by
    rw [signedStieltjesMeasure_add hW (hbv_b.const_mul 25), hW_sm, add_comm]
  have hjd_s := SignedMeasure.toJordanDecomposition_eq_of_eq_add_withDensity hd_meas hd_int
    ht_sing hadd
  have _ : IsFiniteMeasure (volume.withDensity fun u ↦ ENNReal.ofReal (-d u)) :=
    isFiniteMeasure_withDensity_ofReal hd_int.neg.2
  rw [hahnJordanNeg_apply, hjd_s]; dsimp only
  rw [measureReal_add_apply, ht_neg, measureReal_nnreal_smul_apply,
    Real.coe_toNNReal 25 (by norm_num), hahnJordanNeg_apply, hjd_b]

/-- Counterexample to spectral weak convergence under the unnormalized constant-`1` negative-part
tail condition: there exist quasi-infinitely divisible distribution functions `F_seq n` with
spectral pairs `(γ_seq n, G_seq n)` and a quasi-infinitely divisible limit `F` with spectral pair
`(γ, G)` at `τ = 1` such that `F_seq` converges weakly to `F`, the Hahn–Jordan negative variations
are uniformly bounded, and `lim_{r → ∞} sup_n (1 - |G_n^-|(r) + |G_n^-|(-r)) = 0`, yet `G_seq`
does not converge weakly to `G`. -/
theorem exists_qid_counterexample_literal_theorem4 :
    ∃ (F_seq : ℕ → ℝ → ℝ) (γ_seq : ℕ → ℝ) (G_seq : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (γ : ℝ) (G : ℝ → ℝ),
      (∀ n, HasQIDSpectralPair 1 (F_seq n) (γ_seq n) (G_seq n)) ∧ HasQIDSpectralPair 1 F γ G ∧
      WeaklyConvergesBV F_seq F ∧
      BddAbove (Set.range fun n ↦ totalVariationReal (hahnJordanNeg (G_seq n))) ∧
      Filter.Tendsto (fun r ↦ ⨆ n : ℕ, (1 - prefixVariationReal (hahnJordanNeg (G_seq n)) r +
        prefixVariationReal (hahnJordanNeg (G_seq n)) (-r))) Filter.atTop (nhds 0) ∧
      ¬ WeaklyConvergesBV G_seq G := by
  classical
  obtain ⟨a₀, ha₀_Ioo, ha₀_cal⟩ := exists_calibrated_bernoulli_param
  have ha₀ : a₀ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ha₀_Ioo.1, by linarith [ha₀_Ioo.2]⟩
  let F_disc := convPowCdf (bernoulliCdf a₀) 25; let γ_disc : ℝ := (25 : ℕ) * bernoulliDrift a₀
  let G_disc : ℝ → ℝ := fun x ↦ 25 * bernoulliSpectralG a₀ x
  have hqid_d : HasQIDSpectralPair 1 F_disc γ_disc G_disc := by
    simpa [F_disc, γ_disc, G_disc] using
      hasQIDSpectralPair_convPowCdf (hasQIDSpectralPair_bernoulliCdf ha₀) 25
  let F_lim := convCdf cauchyCdf F_disc
  let γ_lim : ℝ := 0 + γ_disc; let G_lim : ℝ → ℝ := cauchyCdf + G_disc
  have hqid_l := hasQIDSpectralPair_convCdf hasQIDSpectralPair_cauchyCdf hqid_d
  let F_seq : ℕ → ℝ → ℝ := fun n ↦ if Even n then F_lim else convCdf (oscCauchyCdf (2 * n)) F_disc
  let γ_seq : ℕ → ℝ := fun n ↦ if Even n then γ_lim else oscDrift (2 * n) + γ_disc
  let G_seq : ℕ → ℝ → ℝ := fun n ↦ if Even n then G_lim else oscSpectralG (2 * n) + G_disc
  have hqid_s (n : ℕ) : HasQIDSpectralPair 1 (F_seq n) (γ_seq n) (G_seq n) := by
    dsimp [F_seq, γ_seq, G_seq]; split_ifs
    · exact hqid_l
    · exact hasQIDSpectralPair_convCdf (hasQIDSpectralPair_oscCauchyCdf (2 * n)) hqid_d
  have hw_F : WeaklyConvergesBV F_seq F_lim := by
    rw [weaklyConvergesBV_iff_tendsto_probabilityMeasure (fun n ↦ (hqid_s n).isCdf) hqid_l.isCdf]
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    simp_rw [← charFunCdf_eq_charFun]
    have ht_osc : Tendsto (fun n : ℕ ↦ oscCharPerturb (2 * n) t) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n ↦ (oscCharPerturb_derivs_and_bounds (2 * n) t).2.2.2.1) ?_
      refine squeeze_zero (fun _ ↦ by unfold oscAmp; positivity) (fun n ↦ ?_)
        (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          (2 * Real.pi * oscAmp * |t|)))
      dsimp [oscFreq]; rw [div_eq_mul_one_div, mul_comm]
      refine mul_le_mul_of_nonneg_right
        ((one_div_le_one_div_of_le (by positivity : (0 : ℝ) < n + 1) ?_).trans_eq (one_div _))
        (by unfold oscAmp; positivity)
      have hsq : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * n + 1)
        nlinarith
      have h3 : (n : ℝ) + 1 ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 3 := by
        have : (n : ℝ) + 1 ≤ ((2 * n + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [mul_le_mul_of_nonneg_left hsq
          (by positivity : (0 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ))]
      push_cast at h3 ⊢; exact h3
    have ht_odd : Tendsto (fun n : ℕ ↦ charFunCdf (convCdf (oscCauchyCdf (2 * n)) F_disc) t)
        atTop (nhds (charFunCdf F_lim t)) := by
      have heq (n : ℕ) : charFunCdf (convCdf (oscCauchyCdf (2 * n)) F_disc) t =
          Complex.exp (oscCharPerturb (2 * n) t) * charFunCdf F_lim t := by
        rw [charFunCdf_convCdf (hasQIDSpectralPair_oscCauchyCdf (2 * n)).isCdf hqid_d.isCdf,
          (hasQIDSpectralPair_oscCauchyCdf (2 * n)).charFunCdf_eq t,
          (zolotarevExponent_oscSpectralG (2 * n) t).2, Complex.exp_add,
          show F_lim = convCdf cauchyCdf F_disc from rfl,
          charFunCdf_convCdf isCdf_cauchyCdf hqid_d.isCdf,
          hasQIDSpectralPair_cauchyCdf.charFunCdf_eq t, zolotarevExponent_def,
          stieltjesIntegral_cauchyCdf_zolotarevKernel, Complex.ofReal_zero, mul_zero,
          zero_add]; ring
      simp_rw [heq]
      simpa using ((Complex.continuous_exp.tendsto 0).comp ht_osc).mul_const (charFunCdf F_lim t)
    rw [Metric.tendsto_atTop] at ht_odd ⊢
    intro ε hε; obtain ⟨N₀, hN₀⟩ := ht_odd ε hε; refine ⟨N₀, fun n hn ↦ ?_⟩
    dsimp [F_seq]; split_ifs
    · simpa [F_lim] using hε
    · exact hN₀ n hn
  have hneg_ev (x : ℝ) :
      hahnJordanNeg G_lim x = 25 * hahnJordanNeg (bernoulliSpectralG a₀) x := by
    have h := hahnJordanNeg_add_bernoulliScale ha₀
      (isRightContBVZeroAtBot_of_isCdf isCdf_cauchyCdf) (measurable_cauchyPDFReal 0 1)
      (integrable_cauchyPDFReal 0 (γ := 1)) signedStieltjesMeasure_cauchyCdf x
    have h0 : (fun u ↦ ENNReal.ofReal (-cauchyPDFReal 0 1 u)) = 0 := funext fun u ↦
      ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (cauchyPDF_pos 0 one_ne_zero u).le)
    simpa [G_lim, G_disc, h0] using h
  have hneg_od (k : ℕ) (x : ℝ) : hahnJordanNeg (oscSpectralG k + G_disc) x =
      25 * hahnJordanNeg (bernoulliSpectralG a₀) x + (volume.withDensity fun u ↦
        ENNReal.ofReal (-(cauchyPDFReal 0 1 u + oscWeightDensity k u))).real (Iic x) := by
    obtain ⟨hm_w, hi_w⟩ := measurable_and_integrable_oscWeightDensity k
    obtain ⟨hbv_c, hsm_c, _⟩ := bv_and_stieltjes_cumDensity hm_w hi_w
    have hsm_o : signedStieltjesMeasure (oscSpectralG k) =
        volume.withDensityᵥ (cauchyPDFReal 0 1 + oscWeightDensity k) := by
      rw [oscSpectralG, signedStieltjesMeasure_add
        (isRightContBVZeroAtBot_of_isCdf isCdf_cauchyCdf) hbv_c, signedStieltjesMeasure_cauchyCdf,
        hsm_c, ← withDensityᵥ_add (integrable_cauchyPDFReal 0 (γ := 1)) hi_w]
    exact hahnJordanNeg_add_bernoulliScale ha₀ (zolotarevExponent_oscSpectralG k 0).1
      ((measurable_cauchyPDFReal 0 1).add hm_w) ((integrable_cauchyPDFReal 0 (γ := 1)).add hi_w)
      hsm_o x
  have hwd_le (k : ℕ) (x : ℝ) : (volume.withDensity fun u ↦ ENNReal.ofReal
      (-(cauchyPDFReal 0 1 u + oscWeightDensity k u))).real (Iic x) ≤ 2 * Real.pi * oscAmp := by
    let gd : ℝ → ℝ := (oscIcc k).indicator fun _ ↦ oscAmp
    have hle_pt (u : ℝ) : -(cauchyPDFReal 0 1 u + oscWeightDensity k u) ≤ gd u := by
      have hc_p := (cauchyPDF_pos 0 one_ne_zero u).le; by_cases hu : u ∈ oscIcc k
      · dsimp only [gd]
        rw [indicator_of_mem hu, oscWeightDensity, oscDensity, indicator_of_mem hu, oscCos]
        have habs :
            |(u ^ 2 / (1 + u ^ 2)) * (oscAmp * Real.cos ((oscFreq k : ℝ) * u))| ≤ oscAmp := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (by unfold oscAmp; positivity)]
          exact (mul_le_of_le_one_left (by unfold oscAmp; positivity)
            ((div_le_one (by positivity)).mpr (by linarith))).trans
            (mul_le_of_le_one_right (by unfold oscAmp; positivity) (Real.abs_cos_le_one _))
        linarith [(abs_le.mp habs).1]
      · simp only [gd, oscWeightDensity, oscDensity, indicator_of_notMem hu, mul_zero, add_zero]
        linarith
    have hlt_t : (volume.withDensity fun u ↦ ENNReal.ofReal (gd u)) univ < ⊤ :=
      (isFiniteMeasure_withDensity_ofReal ((integrableOn_const
        (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc).2).measure_univ_lt_top
    have hm : (volume.withDensity fun u ↦ ENNReal.ofReal
          (-(cauchyPDFReal 0 1 u + oscWeightDensity k u))) (Iic x) ≤
        (volume.withDensity fun u ↦ ENNReal.ofReal (gd u)) univ :=
      (measure_mono (subset_univ _)).trans
        (withDensity_mono (ae_of_all _ fun u ↦ ENNReal.ofReal_le_ofReal (hle_pt u)) univ)
    rw [measureReal_def]; refine (ENNReal.toReal_mono hlt_t.ne hm).trans ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, show
      (fun u ↦ ENNReal.ofReal (gd u)) = (oscIcc k).indicator (fun _ ↦ ENNReal.ofReal oscAmp) from
        funext fun u ↦ by by_cases hu : u ∈ oscIcc k <;> simp [gd, hu],
      lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      add_sub_cancel_left, ← ENNReal.ofReal_mul (by unfold oscAmp; positivity), mul_comm,
      ENNReal.toReal_ofReal (by unfold oscAmp; positivity)]
  have htv_bdd : BddAbove (range fun n ↦ totalVariationReal (hahnJordanNeg (G_seq n))) := by
    refine ⟨1 + 2 * Real.pi * oscAmp, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
    have hbv_n := (hqid_s n).bv_spectral; rw [hbv_n.totalVariationReal_hahnJordanNeg]
    refine le_of_tendsto' hbv_n.bv_hahnJordanNeg.tendsto_limAtTop fun x ↦ ?_
    have hb_le : 25 * hahnJordanNeg (bernoulliSpectralG a₀) x ≤ 1 := by
      have hbv_b := (hasQIDSpectralPair_bernoulliCdf ha₀).bv_spectral
      have hle := hbv_b.bv_hahnJordanNeg.prefixVariationReal_le_totalVariationReal x
      rw [prefixVariationReal_eq_of_monotone hbv_b.bv_hahnJordanNeg (monotone_hahnJordanNeg _) x]
        at hle; linarith
    dsimp [G_seq]; split_ifs
    · rw [hneg_ev x]; linarith [show 0 ≤ 2 * Real.pi * oscAmp by unfold oscAmp; positivity]
    · rw [hneg_od (2 * n) x]; linarith [hwd_le (2 * n) x]
  have htend_lit : Tendsto (fun r ↦ ⨆ n : ℕ,
      (1 - prefixVariationReal (hahnJordanNeg (G_seq n)) r +
        prefixVariationReal (hahnJordanNeg (G_seq n)) (-r))) atTop (nhds 0) := by
    have hev : (fun r ↦ ⨆ n : ℕ, (1 - prefixVariationReal (hahnJordanNeg (G_seq n)) r +
          prefixVariationReal (hahnJordanNeg (G_seq n)) (-r))) =ᶠ[atTop]
        fun r ↦ 1 - 25 * hahnJordanNeg (bernoulliSpectralG a₀) r := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hnr (n : ℕ) : prefixVariationReal (hahnJordanNeg (G_seq n)) (-r) = 0 := by
        rw [prefixVariationReal_eq_of_monotone (hqid_s n).bv_spectral.bv_hahnJordanNeg
          (monotone_hahnJordanNeg _)]
        have hb0 := hahnJordanNeg_bernoulliSpectralG_of_lt_one ha₀ (by linarith : -r < 1)
        dsimp [G_seq]; split_ifs
        · rw [hneg_ev (-r), hb0, mul_zero]
        · rw [hneg_od (2 * n) (-r), hb0, mul_zero, zero_add, measureReal_def,
            withDensity_apply _ measurableSet_Iic]
          have hl0 : (∫⁻ u in Iic (-r), ENNReal.ofReal
              (-(cauchyPDFReal 0 1 u + oscWeightDensity (2 * n) u))) = 0 := by
            refine (setLIntegral_congr_fun measurableSet_Iic fun u (hu : u ≤ -r) ↦ ?_).trans
              lintegral_zero
            have hnot : u ∉ oscIcc (2 * n) := fun hm ↦ by
              have : 0 < oscLeft (2 * n) := by dsimp [oscLeft]; positivity
              linarith [hm.1]
            rw [show oscWeightDensity (2 * n) u = 0 by
              simp [oscWeightDensity, oscDensity, indicator_of_notMem hnot], add_zero]
            exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (cauchyPDF_pos 0 one_ne_zero u).le)
          rw [hl0, ENNReal.toReal_zero]
      have hle_b (n : ℕ) : 1 - prefixVariationReal (hahnJordanNeg (G_seq n)) r +
          prefixVariationReal (hahnJordanNeg (G_seq n)) (-r) ≤
          1 - 25 * hahnJordanNeg (bernoulliSpectralG a₀) r := by
        rw [hnr n, add_zero, prefixVariationReal_eq_of_monotone
          (hqid_s n).bv_spectral.bv_hahnJordanNeg (monotone_hahnJordanNeg _)]
        dsimp [G_seq]; split_ifs
        · rw [hneg_ev r]
        · rw [hneg_od (2 * n) r]; linarith [measureReal_nonneg (μ := volume.withDensity fun u ↦
            ENNReal.ofReal (-(cauchyPDFReal 0 1 u + oscWeightDensity (2 * n) u))) (s := Iic r)]
      have heq0 : 1 - prefixVariationReal (hahnJordanNeg (G_seq 0)) r +
          prefixVariationReal (hahnJordanNeg (G_seq 0)) (-r) =
          1 - 25 * hahnJordanNeg (bernoulliSpectralG a₀) r := by
        rw [hnr 0, add_zero, prefixVariationReal_eq_of_monotone
          (hqid_s 0).bv_spectral.bv_hahnJordanNeg (monotone_hahnJordanNeg _)]
        have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩; simp [G_seq, hev0, hneg_ev r]
      exact le_antisymm (ciSup_le hle_b)
        (heq0 ▸ le_ciSup ⟨1 - 25 * hahnJordanNeg (bernoulliSpectralG a₀) r,
          by rintro _ ⟨n, rfl⟩; exact hle_b n⟩ 0)
    refine Tendsto.congr' hev.symm ?_
    have hbv_b := (hasQIDSpectralPair_bernoulliCdf ha₀).bv_spectral
    have ht_b : Tendsto (hahnJordanNeg (bernoulliSpectralG a₀)) atTop
        (nhds (totalVariationReal (hahnJordanNeg (bernoulliSpectralG a₀)))) :=
      hbv_b.bv_hahnJordanNeg.tendsto_prefixVariationReal_atTop.congr
        (prefixVariationReal_eq_of_monotone hbv_b.bv_hahnJordanNeg (monotone_hahnJordanNeg _))
    have ht25 := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht_b.const_mul 25)
    rw [ha₀_cal, sub_self] at ht25; exact ht25
  have hnot_w : ¬ WeaklyConvergesBV G_seq G_lim := fun hw ↦ by
    obtain ⟨hcont_t, hb_t⟩ := continuous_and_bounded_oscTestFun
    let f_test : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup oscTestFun hcont_t 1
      fun x ↦ (Real.norm_eq_abs _).trans_le (hb_t x)
    have hconv := (weaklyConvergesBV_iff_bcf.mp hw).2.2 f_test; rw [Metric.tendsto_atTop] at hconv
    obtain ⟨N₀, hN₀⟩ := hconv (oscAmp / 8) (by unfold oscAmp; positivity)
    let m := 2 * N₀ + 1; have hm_odd : ¬ Even m := Nat.not_even_two_mul_add_one N₀
    have hdist := hN₀ m (by dsimp [m]; omega); rw [Real.dist_eq] at hdist
    have hint_t (W : ℝ → ℝ) : (signedStieltjesMeasure W).Integrable oscTestFun :=
      integrable_signedStieltjesMeasure_of_bound W hcont_t.aestronglyMeasurable 1
        fun x ↦ (Real.norm_eq_abs _).trans_le (hb_t x)
    have hdiff : stieltjesIntegralReal (G_seq m) f_test - stieltjesIntegralReal G_lim f_test =
        stieltjesIntegralReal (oscSpectralG (2 * m)) oscTestFun -
          stieltjesIntegralReal cauchyCdf oscTestFun := by
      change stieltjesIntegralReal (G_seq m) oscTestFun -
        stieltjesIntegralReal G_lim oscTestFun = _
      rw [show G_seq m = oscSpectralG (2 * m) + G_disc from
        ite_eq_right_iff.mpr fun h ↦ (hm_odd h).elim,
        stieltjesIntegralReal_add_left (zolotarevExponent_oscSpectralG (2 * m) 0).1
          hqid_d.bv_spectral (hint_t _) (hint_t _), show G_lim = cauchyCdf + G_disc from rfl,
        stieltjesIntegralReal_add_left (isRightContBVZeroAtBot_of_isCdf isCdf_cauchyCdf)
          hqid_d.bv_spectral (hint_t _) (hint_t _)]; ring
    have hge := stieltjesIntegralReal_oscSpectralG_sub_cauchyCdf_ge m; rw [← hdiff] at hge
    linarith [(abs_lt.mp hdist).2, show (0 : ℝ) < oscAmp by unfold oscAmp; positivity]
  exact ⟨F_seq, γ_seq, G_seq, F_lim, γ_lim, G_lim, hqid_s, hqid_l, hw_F, htv_bdd, htend_lit,
    hnot_w⟩

end Papers.arxiv_2204_13667

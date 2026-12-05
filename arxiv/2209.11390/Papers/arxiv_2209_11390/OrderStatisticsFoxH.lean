module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Hong Wang, Yaru Fu, Guanghua
   Yang, Shaodan Ma, Xinrong Ye, "Outage Performance and Optimal Design of MIMO-NOMA Enhanced
   Small Cell Networks With Imperfect Channel-State Information", arXiv:2209.11390 (v1),
   https://arxiv.org/abs/2209.11390. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11390.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.CDF

/-!
# Order Statistics and Fox's H-Function Distance-Expectation Transforms

This module formalizes the order-statistic distance distributions and closed-form Fox's H-function
distance-expectation transforms `φ_{k̃}(s)` and `φ_k(s + t)` with their interference-limited
asymptotics (Theorems 1–4, eqs. (26)–(32) and (57)–(60)) from Zheng Shi, Hong Wang, Yaru Fu,
Guanghua Yang, Shaodan Ma, and Xinrong Ye, *Outage Performance and Optimal Design of MIMO-NOMA
Enhanced Small Cell Networks With Imperfect Channel-State Information* (`arXiv:2209.11390v1`),
proved entirely under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11390

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal

/-! ### 1. Order Statistics of i.i.d. Rayleigh Random Variables (eqs. (28), (32), (59)) -/

/-- The law of the `r`-th order statistic (for `1 ≤ r ≤ n`) of `n` i.i.d. real random variables
drawn from `μ`. -/
def orderStatMeasure (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) (μ : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨r - 1, by omega⟩)

/-- Unfolding lemma for `orderStatMeasure`. -/
theorem orderStatMeasure_def (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) (μ : Measure ℝ) :
    orderStatMeasure n r hr hrn μ =
      (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨r - 1, by omega⟩) := by
  rfl

/-- Real-valued density of the `r`-th order statistic of `n` i.i.d. samples with density `f` and
cumulative distribution function `F` (eqs. (28), (32), (59)). -/
def orderStatPDFReal (n r : ℕ) (f F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (r : ℝ) * (Nat.choose n r : ℝ) * (F x) ^ (r - 1) * (1 - F x) ^ (n - r) * f x

/-- Evaluation lemma for `orderStatPDFReal`. -/
@[simp]
theorem orderStatPDFReal_apply (n r : ℕ) (f F : ℝ → ℝ) (x : ℝ) :
    orderStatPDFReal n r f F x =
      (r : ℝ) * (Nat.choose n r : ℝ) * (F x) ^ (r - 1) * (1 - F x) ^ (n - r) * f x := by
  rfl

/-- Random-grouping far-user order-statistic density `f_{d_{k̃}}(x) = 2 F_d(x) f_d(x)`
(eq. (28)). -/
theorem orderStatPDFReal_far_random (f F : ℝ → ℝ) (x : ℝ) :
    orderStatPDFReal 2 2 f F x = 2 * F x * f x := by
  simp [orderStatPDFReal_apply]

/-- Random-grouping near-user order-statistic density `f_{d_k}(x) = 2 (1 - F_d(x)) f_d(x)`
(eq. (59)). -/
theorem orderStatPDFReal_near_random (f F : ℝ → ℝ) (x : ℝ) :
    orderStatPDFReal 2 1 f F x = 2 * (1 - F x) * f x := by
  simp [orderStatPDFReal_apply]

/-- Distance-based grouping order-statistic density for `2 K` users ranked in increasing distance
order (eq. (32)). -/
theorem orderStatPDFReal_distance (K r : ℕ) (f F : ℝ → ℝ) (x : ℝ) :
    orderStatPDFReal (2 * K) r f F x =
      (r : ℝ) * (Nat.choose (2 * K) r : ℝ) * (F x) ^ (r - 1) * (1 - F x) ^ (2 * K - r) * f x := by
  rfl

private def orderStatCDFPoly (n r : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc r n, (Nat.choose n j : ℝ) * u ^ j * (1 - u) ^ (n - j)

private lemma sum_Icc_sub_succ (T : ℕ → ℝ) {r n : ℕ} (hrn : r ≤ n) :
    ∑ j ∈ Finset.Icc r n, (T j - T (j + 1)) = T r - T (n + 1) := by
  induction n with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hrn with rfl | hlt
    · simp
    · have hsplit : Finset.Icc r (m + 1) = insert (m + 1) (Finset.Icc r m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc r m := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]; ring

private lemma hasDerivAt_orderStatCDFPoly {n r : ℕ} (hrn : r ≤ n) (u : ℝ) :
    HasDerivAt (orderStatCDFPoly n r)
      ((r : ℝ) * (Nat.choose n r : ℝ) * u ^ (r - 1) * (1 - u) ^ (n - r)) u := by
  let T : ℕ → ℝ := fun j ↦
    if j ≤ n then (j : ℝ) * (Nat.choose n j : ℝ) * u ^ (j - 1) * (1 - u) ^ (n - j) else 0
  have hterm : ∀ j ∈ Finset.Icc r n,
      HasDerivAt (fun x : ℝ ↦ (Nat.choose n j : ℝ) * x ^ j * (1 - x) ^ (n - j))
        (T j - T (j + 1)) u := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have h1 := (hasDerivAt_pow j u).const_mul (Nat.choose n j : ℝ)
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (n - j))
        (-((n - j : ℕ) : ℝ) * (1 - u) ^ (n - j - 1)) u :=
      (hsub.pow (n - j)).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    by_cases hlt : j < n
    · have hle1 : j + 1 ≤ n := hlt
      have hchoose : (Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ) =
          (Nat.choose n (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_succ_right_eq n j).symm
      simp only [T, hjn, hle1, ↓reduceIte, Nat.add_sub_cancel,
        show n - (j + 1) = n - j - 1 by omega]
      rw [show (Nat.choose n j : ℝ) * ((j : ℝ) * u ^ (j - 1)) * (1 - u) ^ (n - j) +
          (Nat.choose n j : ℝ) * u ^ j * (-((n - j : ℕ) : ℝ) * (1 - u) ^ (n - j - 1)) =
          (j : ℝ) * (Nat.choose n j : ℝ) * u ^ (j - 1) * (1 - u) ^ (n - j) -
          ((Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ)) * u ^ j * (1 - u) ^ (n - j - 1) by ring,
        hchoose]; ring
    · have hjeq : j = n := by omega
      subst hjeq; simp [T, show ¬ (j + 1 ≤ j) by omega]
  have hsum := HasDerivAt.fun_sum hterm
  rw [sum_Icc_sub_succ T hrn] at hsum
  rwa [show T r - T (n + 1) = (r : ℝ) * (Nat.choose n r : ℝ) * u ^ (r - 1) * (1 - u) ^ (n - r) by
    simp [T, hrn, show ¬ (n + 1 ≤ n) by omega]] at hsum

/-- CDF of the `r`-th order statistic of `n` i.i.d. samples from any probability measure `μ`. -/
theorem orderStatMeasure_real_Iic (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (orderStatMeasure n r hr hrn μ).real (Iic t) =
      ∑ j ∈ Finset.Icc r n,
        (Nat.choose n j : ℝ) * (cdf μ t) ^ j * (1 - cdf μ t) ^ (n - j) := by
  classical
  have hmeas_os : Measurable (TauCeti.orderStatistic (n := n) (α := ℝ) ⟨r - 1, by omega⟩) :=
    TauCeti.measurable_orderStatistic _
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have : IsProbabilityMeasure μn := Measure.pi.instIsProbabilityMeasure _
  have hmap : (orderStatMeasure n r hr hrn μ).real (Iic t) =
      μn.real {x : Fin n → ℝ | r ≤ (Finset.univ.filter fun i ↦ x i ≤ t).card} := by
    rw [orderStatMeasure_def, Measure.real_def, Measure.map_apply hmeas_os measurableSet_Iic,
      TauCeti.preimage_orderStatistic_Iic]
    congr 2; ext x; simp only [mem_ofPred_eq]; omega
  rw [hmap]
  let A : Finset (Fin n) → Set (Fin n → ℝ) :=
    fun S ↦ Set.univ.pi fun i : Fin n ↦ if i ∈ S then Iic t else Ioi t
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.powerset.filter fun S ↦ r ≤ S.card
  have hunion : {x : Fin n → ℝ | r ≤ (Finset.univ.filter fun i ↦ x i ≤ t).card} =
      ⋃ S ∈ ℱ, A S := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, ℱ, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, A, Set.mem_univ_pi]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter fun i ↦ x i ≤ t, hx, fun i ↦ ?_⟩
      by_cases hi : x i ≤ t <;> simp [hi, lt_of_not_ge]
    · rintro ⟨S, hS, hx⟩
      have heq : (Finset.univ.filter fun i ↦ x i ≤ t) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hx i
        by_cases hmem : i ∈ S
        · simp only [hmem, ↓reduceIte, mem_Iic] at hi; exact ⟨fun _ ↦ hmem, fun _ ↦ hi⟩
        · simp only [hmem, ↓reduceIte, mem_Ioi] at hi
          exact ⟨fun hle ↦ absurd hle (not_le.mpr hi), fun h ↦ absurd h hmem⟩
      rwa [heq]
  have hdisj : Set.PairwiseDisjoint (↑ℱ : Set (Finset (Fin n))) A := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂; apply hne; ext i
    have h1 := hx₁ i (mem_univ i); have h2 := hx₂ i (mem_univ i)
    by_cases hi₁ : i ∈ S₁ <;> by_cases hi₂ : i ∈ S₂ <;> simp [hi₁, hi₂] at h1 h2 ⊢ <;> linarith
  have hmeasA : ∀ S ∈ ℱ, MeasurableSet (A S) := fun S _ ↦
    MeasurableSet.univ_pi fun i ↦ by
      split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ioi]
  rw [hunion, Measure.real_def, measure_biUnion_finset hdisj hmeasA,
    ENNReal.toReal_sum (fun S _ ↦ measure_ne_top μn _)]
  have hterm : ∀ S : Finset (Fin n),
      (μn (A S)).toReal = (cdf μ t) ^ S.card * (1 - cdf μ t) ^ (n - S.card) := by
    intro S
    have hpi : μn (A S) = ∏ i : Fin n, μ (if i ∈ S then Iic t else Ioi t) := by simp [μn, A]
    rw [hpi, ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl S]
    have h1 : ∏ i ∈ S, (μ (if i ∈ S then Iic t else Ioi t)).toReal = (cdf μ t) ^ S.card := by
      trans ∏ _i ∈ S, (μ (Iic t)).toReal
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      · rw [Finset.prod_const, ← Measure.real_def, cdf_eq_real]
    have h2 : ∏ i ∈ Sᶜ, (μ (if i ∈ S then Iic t else Ioi t)).toReal =
        (1 - cdf μ t) ^ (n - S.card) := by
      trans ∏ _i ∈ Sᶜ, (μ (Ioi t)).toReal
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
      · rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin, ← Measure.real_def,
          show Ioi t = (Iic t)ᶜ by ext y; simp, probReal_compl_eq_one_sub measurableSet_Iic,
          cdf_eq_real]
    rw [h1, h2]
  trans ∑ S ∈ ℱ, (cdf μ t) ^ S.card * (1 - cdf μ t) ^ (n - S.card)
  · exact Finset.sum_congr rfl fun S _ ↦ hterm S
  have hfiber : ℱ =
      (Finset.Icc r n).biUnion (fun j ↦ Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [ℱ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨S.card, ⟨h, by simpa using S.card_le_univ⟩, rfl⟩,
      fun ⟨_, ⟨hj, _⟩, hS⟩ ↦ hS ▸ hj⟩
  rw [hfiber, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2], Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    exact hne ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)

private lemma hasDerivAt_cdf_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (cdf (rayleighMeasure σ)) (rayleighPDFReal σ x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [rayleighPDFReal_of_nonpos hx.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with y hy; exact cdf_rayleighMeasure_of_neg hσ hy)
  · rw [rayleighPDFReal_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have hF0 : cdf (rayleighMeasure σ) 0 = 0 := by
      rw [cdf_rayleighMeasure_of_nonneg hσ le_rfl]; simp
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| / (2 * σ ^ 2)) (fun t ↦ ?_) ?_
    · rw [zero_add, hF0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : 0 ≤ t
      · rw [cdf_rayleighMeasure_of_nonneg hσ ht]
        have hle : 1 - Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ t ^ 2 / (2 * σ ^ 2) := by
          rw [neg_div]; linarith [Real.add_one_le_exp (-(t ^ 2 / (2 * σ ^ 2)))]
        have hnn : 0 ≤ 1 - Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
          have := Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t))
              (by positivity : 0 ≤ 2 * σ ^ 2))
          linarith
        rw [abs_of_nonneg hnn]
        rcases eq_or_lt_of_le ht with rfl | htpos
        · simp
        · rw [abs_of_pos htpos]
          calc t⁻¹ * (1 - Real.exp (-t ^ 2 / (2 * σ ^ 2)))
              ≤ t⁻¹ * (t ^ 2 / (2 * σ ^ 2)) := by gcongr
            _ = t / (2 * σ ^ 2) := by field_simp [htpos.ne']
      · rw [cdf_rayleighMeasure_of_neg hσ (lt_of_not_ge ht), abs_zero, mul_zero]; positivity
    · have ht := ((continuous_abs.div_const (2 * σ ^ 2)).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [abs_zero, zero_div] at ht
  · rw [rayleighPDFReal_of_pos hσ hx]
    have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * σ ^ 2)) (-(2 * x) / (2 * σ ^ 2)) x :=
      ((by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).neg).div_const
        (2 * σ ^ 2)
    refine (((hasDerivAt_const x (1 : ℝ)).sub h1.exp).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact cdf_rayleighMeasure_of_nonneg hσ hy.le)).congr_deriv ?_
    field_simp [hσ.ne']; ring

private lemma orderStatPDFReal_rayleigh_nonneg (n r : ℕ) {σ : ℝ} (x : ℝ) :
    0 ≤ orderStatPDFReal n r (rayleighPDFReal σ) (cdf (rayleighMeasure σ)) x := by
  have hF0 := cdf_nonneg (rayleighMeasure σ) x
  have hsub : 0 ≤ 1 - cdf (rayleighMeasure σ) x := by linarith [cdf_le_one (rayleighMeasure σ) x]
  have hf0 := rayleighPDFReal_nonneg σ x
  dsimp [orderStatPDFReal]; positivity

private lemma orderStatPDFReal_rayleigh_zero (n r : ℕ) {σ x : ℝ} (hx : x ≤ 0) :
    orderStatPDFReal n r (rayleighPDFReal σ) (cdf (rayleighMeasure σ)) x = 0 := by
  dsimp [orderStatPDFReal]; rw [rayleighPDFReal_of_nonpos hx, mul_zero]

private lemma integrable_orderStatPDFReal_rayleigh (n r : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (orderStatPDFReal n r (rayleighPDFReal σ) (cdf (rayleighMeasure σ))) := by
  have hcont : Continuous (orderStatPDFReal n r (rayleighPDFReal σ) (cdf (rayleighMeasure σ))) := by
    have hF := continuous_cdf_rayleighMeasure hσ; have hf := continuous_rayleighPDFReal σ
    unfold orderStatPDFReal; fun_prop
  refine ((integrable_rayleighPDFReal σ).const_mul ((r : ℝ) * (Nat.choose n r : ℝ))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (orderStatPDFReal_rayleigh_nonneg n r x)]
  have hF0 := cdf_nonneg (rayleighMeasure σ) x; have hF1 := cdf_le_one (rayleighMeasure σ) x
  have hsub0 : 0 ≤ 1 - cdf (rayleighMeasure σ) x := by linarith
  have hprod : (cdf (rayleighMeasure σ) x) ^ (r - 1) * (1 - cdf (rayleighMeasure σ) x) ^ (n - r) ≤
      1 := by
    simpa using mul_le_mul (pow_le_one₀ hF0 hF1) (pow_le_one₀ hsub0 (by linarith))
      (pow_nonneg hsub0 _) zero_le_one
  have hf0 := rayleighPDFReal_nonneg σ x
  dsimp [orderStatPDFReal]
  nlinarith [mul_nonneg (by positivity : 0 ≤ (r : ℝ) * (Nat.choose n r : ℝ)) hf0]

/-- Exact density of the `r`-th order statistic of `n` i.i.d. Rayleigh random variables with scale
`σ > 0` (eqs. (28), (32), (59)). -/
theorem orderStatMeasure_eq_withDensity_rayleigh (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    {σ : ℝ} (hσ : 0 < σ) :
    orderStatMeasure n r hr hrn (rayleighMeasure σ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (orderStatPDFReal n r (rayleighPDFReal σ) (cdf (rayleighMeasure σ)) x)) := by
  have : IsProbabilityMeasure (rayleighMeasure σ) := isProbabilityMeasure_rayleighMeasure hσ
  have hmeas_os : Measurable (TauCeti.orderStatistic (n := n) (α := ℝ) ⟨r - 1, by omega⟩) :=
    TauCeti.measurable_orderStatistic _
  have : IsProbabilityMeasure (orderStatMeasure n r hr hrn (rayleighMeasure σ)) := by
    rw [orderStatMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff hmeas_os.aemeasurable).mpr
      (Measure.pi.instIsProbabilityMeasure _)
  let g := orderStatPDFReal n r (rayleighPDFReal σ) (cdf (rayleighMeasure σ))
  have hg_cont : Continuous g := by
    have hF := continuous_cdf_rayleighMeasure hσ; have hf := continuous_rayleighPDFReal σ
    unfold g orderStatPDFReal; fun_prop
  have hg_int : Integrable g := integrable_orderStatPDFReal_rayleigh n r hσ
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have : IsFiniteMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (g x)) hg_int.2
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have h1 : orderStatMeasure n r hr hrn (rayleighMeasure σ) (Iic t) =
      ENNReal.ofReal (orderStatCDFPoly n r (cdf (rayleighMeasure σ) t)) := by
    have hreal := orderStatMeasure_real_Iic n r hr hrn (rayleighMeasure σ) t
    rw [Measure.real_def] at hreal
    dsimp only [orderStatCDFPoly]
    rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 : ν (Iic t) = ENNReal.ofReal (orderStatCDFPoly n r (cdf (rayleighMeasure σ) t)) := by
    rw [withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (ae_of_all _ fun x ↦ orderStatPDFReal_rayleigh_nonneg n r x)]
    congr 1
    have hP0 : orderStatCDFPoly n r 0 = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp [zero_pow this]
    by_cases ht : t ≤ 0
    · have hzero : ∫ x in Iic t, g x = 0 := setIntegral_eq_zero_of_forall_eq_zero
        fun x hx ↦ orderStatPDFReal_rayleigh_zero n r (hx.trans ht)
      have hFt : cdf (rayleighMeasure σ) t = 0 := by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · rw [cdf_rayleighMeasure_of_nonneg hσ le_rfl]; simp
        · exact cdf_rayleighMeasure_of_neg hσ hlt
      rw [hzero, hFt, hP0]
    · push Not at ht
      have hsplit : ∫ x in Iic t, g x = ∫ x in Ioc (0 : ℝ) t, g x := by
        have hunion : Iic t = Iic 0 ∪ Ioc 0 t := by
          ext x; simp only [mem_Iic, mem_union, mem_Ioc]
          exact ⟨fun hx ↦ if h0 : x ≤ 0 then Or.inl h0 else Or.inr ⟨lt_of_not_ge h0, hx⟩,
            fun h ↦ h.elim (fun h0 ↦ h0.trans ht.le) And.right⟩
        have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 t) :=
          Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt.mpr hx₁ hx₂.1
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn
          hg_int.integrableOn, setIntegral_eq_zero_of_forall_eq_zero
            (fun x hx ↦ orderStatPDFReal_rayleigh_zero n r hx), zero_add]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun y ↦ orderStatCDFPoly n r (cdf (rayleighMeasure σ) y)) (g x) x :=
        fun x _ ↦ (hasDerivAt_orderStatCDFPoly hrn (cdf (rayleighMeasure σ) x)).comp x
          (hasDerivAt_cdf_rayleighMeasure hσ x)
      rw [hsplit, ← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 t),
        show cdf (rayleighMeasure σ) 0 = 0 by rw [cdf_rayleighMeasure_of_nonneg hσ le_rfl]; simp,
        hP0, sub_zero]
  rw [h1, h2]

/-! ### 2. Master Complex-Argument Fox's H-Function Laplace Integral Identity -/

/-- Valid vertical-strip membership for `nomaFoxH α c₀`: for `2 < α` and `0 < c₀ < 2 / α`,
`IsFoxHStrip 1 1 ![0] ![α / 2] ![0] ![1] c₀` holds. -/
theorem nomaFoxH_isFoxHStrip {α c₀ : ℝ} (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α) :
    Hypergeometric.IsFoxHStrip 1 1 ![0] ![α / 2] ![0] ![1] c₀ := by
  refine Hypergeometric.isFoxHStrip_of_foxHConvergenceCoeff_pos 1 1 ![0] ![α / 2] ![0] ![1] c₀
    le_rfl le_rfl (fun j ↦ by fin_cases j; dsimp; linarith) (fun j ↦ by fin_cases j; simp)
    (by rw [Hypergeometric.foxHConvergenceCoeff_def]; simp; linarith)
    (fun j _ ↦ by fin_cases j; simp [hc₀])
    (fun j _ ↦ by
      fin_cases j; change 0 < 1 - (0 : ℂ).re - (α / 2) * c₀
      simp only [Complex.zero_re, sub_zero]
      have := (lt_div_iff₀ (by linarith : 0 < α)).mp hc₁; linarith)
    (fun j hj ↦ by fin_cases j; simp at hj) (fun j hj ↦ by fin_cases j; simp at hj)

private lemma foxH_zero_one_isFoxHStrip {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Hypergeometric.IsFoxHStrip 1 0 ![] ![] ![0] ![1] c₀ :=
  Hypergeometric.isFoxHStrip_of_foxHConvergenceCoeff_pos 1 0 ![] ![] ![0] ![1] c₀
    le_rfl le_rfl (fun j ↦ j.elim0) (fun j ↦ by fin_cases j; simp)
    (by rw [Hypergeometric.foxHConvergenceCoeff_def]; simp)
    (fun j _ ↦ by fin_cases j; simp [hc₀]) (fun j ↦ j.elim0)
    (fun j hj ↦ by fin_cases j; simp at hj) (fun j ↦ j.elim0)

private lemma arg_exp_of_mem_Ioc {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    (Complex.exp w).arg = w.im := by
  rw [← Complex.log_im, Complex.log_exp h1 h2]

private lemma arg_mul_of_mem_Ioc {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : -π < z.arg + w.arg) (h2 : z.arg + w.arg ≤ π) :
    (z * w).arg = z.arg + w.arg := by
  rw [← Complex.log_im, Complex.log_mul hz hw ⟨h1, h2⟩, Complex.add_im, Complex.log_im,
    Complex.log_im]

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have habs : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have htan : Real.tan z.arg = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz0,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hz0)]
  rw [← htan, Real.arctan_tan (neg_lt_of_abs_lt habs) (lt_of_abs_lt habs)]

private lemma arctan_nonpos_iff {x : ℝ} : Real.arctan x ≤ 0 ↔ x ≤ 0 := by
  rw [← neg_nonneg, ← Real.arctan_neg, Real.arctan_nonneg, neg_nonneg]

private lemma arg_cpow_ofReal_eq_mul_arg {s : ℂ} {r : ℝ}
    (hs : 0 < s.re) (hr0 : 0 < r) (hr1 : r < 1) :
    (s ^ (r : ℂ)).arg = r * s.arg := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have harg : |s.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have hmul_abs : |r * s.arg| < π := by
    rw [abs_mul, abs_of_pos hr0]; nlinarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hs0]
  have him : (Complex.log s * (r : ℂ)).im = r * s.arg := by
    simp [Complex.mul_im, Complex.log_im, mul_comm]
  rw [arg_exp_of_mem_Ioc (by rw [him]; exact neg_lt_of_abs_lt hmul_abs)
    (by rw [him]; exact (lt_of_abs_lt hmul_abs).le), him]

private lemma re_cpow_two_div_pos {α : ℝ} {s : ℂ} (hα : 2 < α) (hs : 0 < s.re) :
    0 < (s ^ ((2 / α : ℝ) : ℂ)).re := by
  have h2α0 : 0 < 2 / α := by positivity
  have h2α1 : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα
  have hu_arg : |(s ^ ((2 / α : ℝ) : ℂ)).arg| < π / 2 := by
    rw [arg_cpow_ofReal_eq_mul_arg hs h2α0 h2α1, abs_mul, abs_of_pos h2α0]
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
    nlinarith [abs_nonneg s.arg]
  rcases Complex.abs_arg_lt_pi_div_two_iff.mp hu_arg with hre | hzero
  · exact hre
  · exfalso
    have : s ^ ((2 / α : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (Complex.ne_zero_of_re_pos hs)
    exact this hzero

private lemma re_add_omega_cpow_ge {α mCoeff ω : ℝ} {s : ℂ}
    (hα : 2 < α) (hω : 0 ≤ ω) (hs : 0 < s.re) :
    mCoeff ≤ ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ)).re := by
  have := re_cpow_two_div_pos hα hs
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  nlinarith

private lemma re_nomaB_ge {α lamB mCoeff ω : ℝ} {s : ℂ}
    (hα : 2 < α) (hlam : 0 < lamB) (hω : 0 ≤ ω) (hs : 0 < s.re) :
    Real.pi * lamB * mCoeff ≤
      (((Real.pi * lamB : ℝ) : ℂ) *
        ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))).re := by
  have h1 := re_add_omega_cpow_ge (mCoeff := mCoeff) hα hω hs
  have hpi : 0 < Real.pi * lamB := by positivity
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith

private lemma re_nomaFoxH_arg_pos {α η lamB mCoeff ω : ℝ} {s : ℂ}
    (hα : 2 < α) (hη : 0 < η) (hlam : 0 < lamB) (hm : 0 < mCoeff) (hω : 0 ≤ ω) (hs : 0 < s.re) :
    let B : ℂ := ((Real.pi * lamB : ℝ) : ℂ) * ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))
    0 < (((η : ℂ) * s) * B ^ (-(α / 2 : ℂ))).re := by
  intro B
  have h2α0 : 0 < 2 / α := by positivity
  have h2α1 : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα
  let u : ℂ := s ^ ((2 / α : ℝ) : ℂ)
  have hu_re : 0 < u.re := re_cpow_two_div_pos hα hs
  have hu_arg : u.arg = (2 / α) * s.arg := arg_cpow_ofReal_eq_mul_arg hs h2α0 h2α1
  have hB_re : 0 < B.re := lt_of_lt_of_le (by positivity) (re_nomaB_ge hα hlam hω hs)
  have hB_arg : B.arg = Real.arctan (B.im / B.re) := arg_eq_arctan_of_re_pos hB_re
  have hu_atan : u.arg = Real.arctan (u.im / u.re) := arg_eq_arctan_of_re_pos hu_re
  have hratio : B.im / B.re = (ω * u.im) / (mCoeff + ω * u.re) := by
    have hre : B.re = (Real.pi * lamB) * (mCoeff + ω * u.re) := by simp [B, u]
    have him : B.im = (Real.pi * lamB) * (ω * u.im) := by simp [B, u]
    rw [him, hre, mul_div_mul_left _ _ (by positivity)]
  have hden : 0 < mCoeff + ω * u.re := by nlinarith
  have hmul_u : (α / 2) * u.arg = s.arg := by rw [hu_arg]; field_simp [(by linarith : α ≠ 0)]
  have hbounds : |(α / 2) * B.arg| ≤ |s.arg| ∧ |s.arg - (α / 2) * B.arg| ≤ |s.arg| := by
    by_cases hs_nn : 0 ≤ s.arg
    · have hu_nn : 0 ≤ u.arg := by rw [hu_arg]; positivity
      have hu_im : 0 ≤ u.im := (div_nonneg_iff.mp (Real.arctan_nonneg.mp (hu_atan ▸ hu_nn))).elim
        And.left fun h ↦ absurd h.2 (not_le.mpr hu_re)
      have h1 : 0 ≤ B.arg := hB_arg.symm ▸ Real.arctan_nonneg.mpr (by rw [hratio]; positivity)
      have h2 : B.arg ≤ u.arg := by
        rw [hB_arg, hu_atan]
        exact Real.arctan_mono (by rw [hratio, div_le_div_iff₀ hden hu_re]; nlinarith)
      have h3 : 0 ≤ (α / 2) * B.arg := by positivity
      have h4 : (α / 2) * B.arg ≤ s.arg := hmul_u ▸ by gcongr
      rw [abs_of_nonneg hs_nn, abs_of_nonneg h3, abs_of_nonneg (by linarith)]
      exact ⟨h4, by linarith⟩
    · have hs_np : s.arg ≤ 0 := le_of_not_ge hs_nn
      have hu_np : u.arg ≤ 0 := by rw [hu_arg]; exact mul_nonpos_of_nonneg_of_nonpos h2α0.le hs_np
      have hu_im : u.im ≤ 0 := (div_nonpos_iff.mp (arctan_nonpos_iff.mp (hu_atan ▸ hu_np))).elim
        (fun h ↦ absurd h.2 (not_le.mpr hu_re)) And.left
      have h1 : u.arg ≤ B.arg := by
        rw [hB_arg, hu_atan]
        exact Real.arctan_mono (by rw [hratio, div_le_div_iff₀ hu_re hden]; nlinarith)
      have h2 : B.arg ≤ 0 := hB_arg.symm ▸ arctan_nonpos_iff.mpr (by
        rw [hratio]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hω hu_im) hden.le)
      have h3 : (α / 2) * B.arg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
      have h4 : s.arg ≤ (α / 2) * B.arg := hmul_u ▸ by gcongr
      rw [abs_of_nonpos hs_np, abs_of_nonpos h3, abs_of_nonpos (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have hB0 : B ≠ 0 := Complex.ne_zero_of_re_pos hB_re
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hs_arg : |s.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have hpow_ne : B ^ (-(α / 2 : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hB0
  have harg_pow : (B ^ (-(α / 2 : ℂ))).arg = -((α / 2) * B.arg) := by
    rw [Complex.cpow_def_of_ne_zero hB0]
    have him : (Complex.log B * (-(α / 2 : ℂ))).im = -((α / 2) * B.arg) := by
      rw [show (-(α / 2 : ℂ)) = ((-(α / 2) : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
    have hlt := lt_of_le_of_lt hbounds.1 hs_arg
    rw [arg_exp_of_mem_Ioc (by rw [him]; linarith [lt_of_abs_lt hlt, Real.pi_pos])
      (by rw [him]; linarith [neg_lt_of_abs_lt hlt, Real.pi_pos]), him]
  have harg_ηs : ((η : ℂ) * s).arg = s.arg := Complex.arg_real_mul s hη
  have hdiff_lt : |s.arg - (α / 2) * B.arg| < π / 2 := lt_of_le_of_lt hbounds.2 hs_arg
  have harg_z : (((η : ℂ) * s) * B ^ (-(α / 2 : ℂ))).arg = s.arg - (α / 2) * B.arg := by
    rw [arg_mul_of_mem_Ioc (mul_ne_zero hη0 hs0) hpow_ne
      (by rw [harg_ηs, harg_pow]; linarith [neg_lt_of_abs_lt hdiff_lt, Real.pi_pos])
      (by rw [harg_ηs, harg_pow]; linarith [(lt_of_abs_lt hdiff_lt).le, Real.pi_pos]),
      harg_ηs, harg_pow]; ring
  exact (Complex.abs_arg_lt_pi_div_two_iff.mp (harg_z.symm ▸ hdiff_lt)).resolve_right
    (mul_ne_zero (mul_ne_zero hη0 hs0) hpow_ne)

private lemma integrableOn_rpow_mul_exp_neg_Ioi {p a : ℝ} (hp : -1 < p) (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * Real.exp (-a * y)) (Ioi 0) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ a ^ (-p) * (Real.exp (-(a * y)) * (a * y) ^ p)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ Real.exp (-y) * y ^ p) 0 ha).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent (s := p + 1) (by linarith))
    ).const_mul (a ^ (-p))
  refine h1.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow ha.le hy.le, mul_left_comm (a ^ (-p)), ← mul_assoc (a ^ (-p)),
    ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul, mul_comm, neg_mul]

private lemma integrableOn_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-a * y)) (Ioi 0) := by
  simpa [Real.rpow_zero] using integrableOn_rpow_mul_exp_neg_Ioi (p := 0) (by norm_num) ha

private lemma nomaFoxHKernel_eq (α c₀ t : ℝ) :
    Hypergeometric.foxHKernel 1 1 ![0] ![α / 2] ![0] ![1] ((c₀ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.Gamma ((c₀ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.Gamma (((1 - α / 2 * c₀ : ℝ) : ℂ) - ((α / 2 * t : ℝ) : ℂ) * Complex.I) := by
  rw [Hypergeometric.foxHKernel_def]
  have h1 : (Finset.univ.filter fun j : Fin 1 ↦ j.1 < 1) = Finset.univ := by
    ext j; fin_cases j; simp
  have h2 : (Finset.univ.filter fun j : Fin 1 ↦ 1 ≤ j.1) = ∅ := by
    ext j; fin_cases j; simp
  rw [h1, h2, Finset.prod_empty, Finset.prod_empty, mul_one, div_one, Fin.prod_univ_one,
    Fin.prod_univ_one]
  change Complex.Gamma ((0 : ℂ) + ((1 : ℝ) : ℂ) * ((c₀ : ℂ) + (t : ℂ) * Complex.I)) *
      Complex.Gamma (1 - (0 : ℂ) - ((α / 2 : ℝ) : ℂ) * ((c₀ : ℂ) + (t : ℂ) * Complex.I)) = _
  congr 1
  · congr 1; simp
  · congr 1; push_cast; ring

private lemma continuous_nomaFoxHKernel {α c₀ : ℝ}
    (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α) :
    Continuous fun t : ℝ ↦
      Hypergeometric.foxHKernel 1 1 ![0] ![α / 2] ![0] ![1] ((c₀ : ℂ) + (t : ℂ) * Complex.I) := by
  have h1 : Continuous fun t : ℝ ↦ Complex.Gamma ((c₀ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre; linarith).continuousAt.comp
        (f := fun y : ℝ ↦ (c₀ : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
  have h2 : Continuous fun t : ℝ ↦
      Complex.Gamma (((1 - α / 2 * c₀ : ℝ) : ℂ) - ((α / 2 * t : ℝ) : ℂ) * Complex.I) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        have := (lt_div_iff₀ (by linarith : 0 < α)).mp hc₁; linarith).continuousAt.comp
        (f := fun y : ℝ ↦ ((1 - α / 2 * c₀ : ℝ) : ℂ) - ((α / 2 * y : ℝ) : ℂ) * Complex.I)
        (by fun_prop)
  exact (h1.mul h2).congr fun t ↦ (nomaFoxHKernel_eq α c₀ t).symm

private lemma integrable_nomaFoxH_tail_bound {α c₀ : ℝ}
    (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α) :
    Integrable fun t : ℝ ↦
      (c₀ + 1 + |t|) *
        ‖Hypergeometric.foxHKernel 1 1 ![0] ![α / 2] ![0] ![1] ((c₀ : ℂ) + (t : ℂ) * Complex.I)‖ *
        Real.exp (π * |t|) := by
  have hK_cont := continuous_nomaFoxHKernel hα hc₀ hc₁
  have hcont : Continuous fun t : ℝ ↦ (c₀ + 1 + |t|) *
      ‖Hypergeometric.foxHKernel 1 1 ![0] ![α / 2] ![0] ![1] ((c₀ : ℂ) + (t : ℂ) * Complex.I)‖ *
      Real.exp (π * |t|) := by fun_prop
  obtain ⟨_, C₁, _, hC₁, hG₁⟩ := Complex.exists_vertical_Gamma_bounds c₀
  obtain ⟨_, C₂, _, hC₂, hG₂⟩ := Complex.exists_vertical_Gamma_bounds (1 - α / 2 * c₀)
  let δ : ℝ := π / 2 * (α / 2 - 1)
  have hδ : 0 < δ := by dsimp [δ]; nlinarith [Real.pi_pos]
  let μ : ℝ := (c₀ - 1 / 2) + (1 - α / 2 * c₀ - 1 / 2) + 1
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (μ + 2) * Real.exp (-δ * r)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ + 2) δ hδ
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let M : ℝ := max (max R 1) (c₀ + 1)
  have hM1 : 1 ≤ M := (le_max_right R 1).trans (le_max_left _ _)
  let Ctot : ℝ := 2 * C₁ * C₂ * (α / 2) ^ (1 - α / 2 * c₀ - 1 / 2)
  have hCtot : 0 < Ctot := by dsimp [Ctot]; positivity
  have htail : IntegrableOn (fun t : ℝ ↦ (c₀ + 1 + |t|) *
      ‖Hypergeometric.foxHKernel 1 1 ![0] ![α / 2] ![0] ![1] ((c₀ : ℂ) + (t : ℂ) * Complex.I)‖ *
      Real.exp (π * |t|)) {t : ℝ | M ≤ |t|} := by
    refine ((integrable_inv_one_add_sq.const_mul (2 * Ctot)).integrableOn).mono'
      hcont.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_le measurable_const measurable_norm)).mono fun t ht ↦ ?_)
    have hMt : M ≤ |t| := ht
    have ht1 : 1 ≤ |t| := hM1.trans hMt
    have ht_pos : 0 < |t| := zero_lt_one.trans_le ht1
    have habs_αt : |α / 2 * t| = (α / 2) * |t| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < α / 2)]
    have hαt : 1 ≤ |α / 2 * t| := by rw [habs_αt]; nlinarith
    have h1 := (hG₁ t ht1).2
    have h2 : ‖Complex.Gamma (((1 - α / 2 * c₀ : ℝ) : ℂ) -
        ((α / 2 * t : ℝ) : ℂ) * Complex.I)‖ ≤
        C₂ * |α / 2 * t| ^ (1 - α / 2 * c₀ - 1 / 2) * Real.exp (-π * |α / 2 * t| / 2) := by
      rw [Complex.norm_Gamma_sub_mul_I]; exact (hG₂ (α / 2 * t) hαt).2
    have hlin : c₀ + 1 + |t| ≤ 2 * |t| := by
      linarith [(le_max_right (max R 1) (c₀ + 1)).trans hMt]
    have hball : |t| ^ (μ + 2) * Real.exp (-δ * |t|) ≤ 1 := by
      have hb := Metric.mem_ball.mp
        (hR |t| (((le_max_left R 1).trans (le_max_left _ _)).trans hMt))
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hb; exact hb.le
    have hinv : (|t| ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      have ht_sq : 1 ≤ t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      rw [inv_le_comm₀ (sq_pos_of_pos ht_pos) (by positivity),
        show 2 * (1 + t ^ 2)⁻¹ = 2 / (1 + t ^ 2) by ring, inv_div, div_le_iff₀ (by positivity),
        sq_abs]; linarith
    rw [Real.norm_of_nonneg (by positivity), nomaFoxHKernel_eq α c₀ t, norm_mul]
    have hstep1 : (c₀ + 1 + |t|) *
        (‖Complex.Gamma ((c₀ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖Complex.Gamma (((1 - α / 2 * c₀ : ℝ) : ℂ) - ((α / 2 * t : ℝ) : ℂ) * Complex.I)‖) *
        Real.exp (π * |t|) ≤ Ctot * (|t| ^ μ * Real.exp (-δ * |t|)) := by
      calc _ ≤ (2 * |t|) *
            ((C₁ * |t| ^ (c₀ - 1 / 2) * Real.exp (-π * |t| / 2)) *
              (C₂ * |α / 2 * t| ^ (1 - α / 2 * c₀ - 1 / 2) * Real.exp (-π * |α / 2 * t| / 2))) *
            Real.exp (π * |t|) := by gcongr
        _ = Ctot * (|t| ^ μ * Real.exp (-δ * |t|)) := by
            rw [habs_αt, Real.mul_rpow (by linarith : 0 ≤ α / 2) ht_pos.le]
            have hexp : Real.exp (-π * |t| / 2) * Real.exp (-π * (α / 2 * |t|) / 2) *
                Real.exp (π * |t|) = Real.exp (-δ * |t|) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ]; ring
            have hpow : |t| * |t| ^ (c₀ - 1 / 2) * |t| ^ (1 - α / 2 * c₀ - 1 / 2) = |t| ^ μ := by
              calc _ = |t| ^ (1 : ℝ) * |t| ^ (c₀ - 1 / 2) * |t| ^ (1 - α / 2 * c₀ - 1 / 2) := by
                        rw [Real.rpow_one]
                _ = |t| ^ (1 + (c₀ - 1 / 2) + (1 - α / 2 * c₀ - 1 / 2)) := by
                        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
                _ = |t| ^ μ := by congr 1; dsimp [μ]; ring
            dsimp [Ctot]; rw [← hpow, ← hexp]; ring
    have hstep2 : |t| ^ μ * Real.exp (-δ * |t|) =
        (|t| ^ (μ + 2) * Real.exp (-δ * |t|)) * (|t| ^ 2)⁻¹ := by
      have hpow2 : |t| ^ (μ + 2) = |t| ^ μ * |t| ^ 2 := by rw [Real.rpow_add ht_pos, Real.rpow_two]
      rw [hpow2]; field_simp [(sq_pos_of_pos ht_pos).ne']
    calc _ ≤ Ctot * ((|t| ^ (μ + 2) * Real.exp (-δ * |t|)) * (|t| ^ 2)⁻¹) := by
            rw [← hstep2]; exact hstep1
      _ ≤ Ctot * (1 * (2 * (1 + t ^ 2)⁻¹)) := by gcongr
      _ = 2 * Ctot * (1 + t ^ 2)⁻¹ := by ring
  have huniv : (univ : Set ℝ) = Icc (-M) M ∪ {t : ℝ | M ≤ |t|} := by
    ext t; simp only [mem_univ, mem_union, mem_Icc, mem_ofPred_eq, true_iff]
    exact if hle : |t| ≤ M then Or.inl (abs_le.mp hle) else Or.inr (le_of_not_ge hle)
  rw [← integrableOn_univ, huniv]
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).union htail

private lemma differentiableOn_nomaFoxH {α c₀ : ℝ}
    (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α) :
    DifferentiableOn ℂ (nomaFoxH α c₀) Complex.slitPlane := by
  intro z₀ hz₀
  have hz₀_ne : z₀ ≠ 0 := Complex.slitPlane_ne_zero hz₀
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp Complex.isOpen_slitPlane z₀ hz₀
  let ε : ℝ := min r₁ (‖z₀‖ / 2)
  have hε_pos : 0 < ε := lt_min hr₁_pos (by positivity)
  have hball_sub : Metric.ball z₀ ε ⊆ Complex.slitPlane :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  let K : ℝ → ℂ := fun t ↦
    Hypergeometric.foxHKernel 1 1 ![0] ![α / 2] ![0] ![1] ((c₀ : ℂ) + (t : ℂ) * Complex.I)
  have hK_cont : Continuous K := continuous_nomaFoxHKernel hα hc₀ hc₁
  let F : ℂ → ℝ → ℂ := fun z t ↦ K t * z ^ (-((c₀ : ℂ) + (t : ℂ) * Complex.I))
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    K t * (-((c₀ : ℂ) + (t : ℂ) * Complex.I)) * z ^ (-((c₀ : ℂ) + (t : ℂ) * Complex.I) - 1)
  let C_norm : ℝ := (‖z₀‖ / 2) ^ (-c₀ - 1)
  let bound : ℝ → ℝ := fun t ↦ C_norm * ((c₀ + 1 + |t|) * ‖K t‖ * Real.exp (π * |t|))
  have hbound_int : Integrable bound :=
    (integrable_nomaFoxH_tail_bound hα hc₀ hc₁).const_mul C_norm
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ hε_pos] with z hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (hball_sub hz)
    have hcpow_cont : Continuous fun t : ℝ ↦ z ^ (-((c₀ : ℂ) + (t : ℂ) * Complex.I)) := by
      have : (fun t : ℝ ↦ z ^ (-((c₀ : ℂ) + (t : ℂ) * Complex.I))) =
          fun t : ℝ ↦ Complex.exp (Complex.log z * (-((c₀ : ℂ) + (t : ℂ) * Complex.I))) := by
        ext t; exact Complex.cpow_def_of_ne_zero hz0 _
      rw [this]; fun_prop
    exact (hK_cont.mul hcpow_cont).aestronglyMeasurable
  have hexp_arg : ∀ (z : ℂ) (t : ℝ), Real.exp (-(z.arg * -t)) ≤ Real.exp (π * |t|) := fun z t ↦
    Real.exp_le_exp.mpr <| calc -(z.arg * -t) = t * z.arg := by ring
      _ ≤ |t * z.arg| := le_abs_self _
      _ = |t| * |z.arg| := abs_mul _ _
      _ ≤ |t| * π := by gcongr; exact Complex.abs_arg_le_pi z
      _ = π * |t| := mul_comm _ _
  have hF_int : Integrable (F z₀) volume := by
    refine ((integrable_nomaFoxH_tail_bound hα hc₀ hc₁).const_mul (‖z₀‖ ^ (-c₀))).mono'
      hF_meas.self_of_nhds (ae_of_all _ fun t ↦ ?_)
    dsimp [F]; rw [norm_mul, Complex.norm_cpow_of_ne_zero hz₀_ne]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_im,
      Complex.add_im, Complex.mul_im, zero_add]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    have hle1 : 1 ≤ c₀ + 1 + |t| := by linarith [abs_nonneg t]
    have hexp := hexp_arg z₀ t
    calc ‖K t‖ * (‖z₀‖ ^ (-c₀) * Real.exp (-(z₀.arg * -t)))
        = ‖z₀‖ ^ (-c₀) * (1 * ‖K t‖ * Real.exp (-(z₀.arg * -t))) := by ring
      _ ≤ ‖z₀‖ ^ (-c₀) * ((c₀ + 1 + |t|) * ‖K t‖ * Real.exp (π * |t|)) := by gcongr
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have heq : F' z₀ = fun t ↦ F z₀ t * ((-((c₀ : ℂ) + (t : ℂ) * Complex.I)) * z₀⁻¹) := by
      ext t; dsimp [F, F']
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hz₀_ne, Complex.cpow_neg_one]; ring
    rw [heq]
    exact hF_meas.self_of_nhds.mul (by fun_prop : Continuous fun t : ℝ ↦
      (-((c₀ : ℂ) + (t : ℂ) * Complex.I)) * z₀⁻¹).aestronglyMeasurable
  have hbound_le : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ ε, ‖F' z t‖ ≤ bound t :=
    ae_of_all _ fun t z hz ↦ by
      have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero (hball_sub hz)
      have hz_norm_ge : ‖z₀‖ / 2 ≤ ‖z‖ := by
        have hb := Metric.mem_ball.mp hz; rw [dist_eq_norm] at hb
        have htri := norm_sub_norm_le z₀ z; rw [norm_sub_rev] at htri
        linarith [lt_of_lt_of_le hb (min_le_right _ _)]
      have hpow_le : ‖z‖ ^ (-c₀ - 1) ≤ (‖z₀‖ / 2) ^ (-c₀ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hz_norm_ge (by linarith)
      have hst_le : ‖-((c₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ c₀ + 1 + |t| := by
        calc _ = ‖(c₀ : ℂ) + (t : ℂ) * Complex.I‖ := norm_neg _
          _ ≤ ‖(c₀ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = c₀ + |t| := by simp [Complex.norm_real, abs_of_pos hc₀]
          _ ≤ c₀ + 1 + |t| := by linarith
      dsimp [F', bound, C_norm]; rw [norm_mul, norm_mul, Complex.norm_cpow_of_ne_zero hz_ne]
      simp only [Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.one_re, Complex.sub_im, Complex.neg_im, Complex.add_im, Complex.mul_im, zero_add,
        Complex.one_im]
      rw [div_eq_mul_inv, ← Real.exp_neg]; have hexp := hexp_arg z t
      calc ‖K t‖ * ‖-((c₀ : ℂ) + (t : ℂ) * Complex.I)‖ *
            (‖z‖ ^ (-c₀ - 1) * Real.exp (-(z.arg * -t)))
          ≤ ‖K t‖ * (c₀ + 1 + |t|) * ((‖z₀‖ / 2) ^ (-c₀ - 1) * Real.exp (π * |t|)) := by gcongr
        _ = (‖z₀‖ / 2) ^ (-c₀ - 1) * ((c₀ + 1 + |t|) * ‖K t‖ * Real.exp (π * |t|)) := by ring
  have hdiff : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (fun w ↦ F w t) (F' z t) z :=
    ae_of_all _ fun t z hz ↦ by
      simpa [F, F', mul_assoc] using
        ((hasDerivAt_id z).cpow_const (c := -((c₀ : ℂ) + (t : ℂ) * Complex.I))
          (hball_sub hz)).const_mul (K t)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε_pos)
    hF_meas hF_int hF'_meas hbound_le hbound_int hdiff
  rw [show nomaFoxH α c₀ = fun z ↦ ((2 * Real.pi : ℂ)⁻¹) * ∫ t : ℝ, F z t by
    ext z; rw [nomaFoxH_def, Hypergeometric.foxH_def]]
  exact ((hres.2.const_mul ((2 * Real.pi : ℂ)⁻¹)).differentiableAt).differentiableWithinAt

/-- Master complex-argument Fox's H-function Laplace integral identity for `Re(s) > 0`
(used in Theorems 1–4, eqs. (26), (30), (57), (60)). -/
theorem integral_Ioi_exp_neg_rpow_sub_mul_eq_nomaFoxH {α c₀ η lamB mCoeff ω : ℝ} {s : ℂ}
    (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α)
    (hη : 0 < η) (hlam : 0 < lamB) (hm : 0 < mCoeff) (hω : 0 ≤ ω) (hs : 0 < s.re) :
    let B : ℂ := ((Real.pi * lamB : ℝ) : ℂ) * ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))
    ((Real.pi * lamB : ℝ) : ℂ) *
        ∫ y in Ioi (0 : ℝ),
          Complex.exp (-((η : ℂ) * s) * ((y ^ (α / 2) : ℝ) : ℂ) - B * (y : ℂ)) =
      ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))⁻¹ *
        nomaFoxH α c₀ (((η : ℂ) * s) * B ^ (-(α / 2 : ℂ))) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    have hx' : 0 < x.re := hx; have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy'
    · have : 0 ≤ b * y.re := mul_nonneg hb hy'.le; nlinarith
  let Bfn : ℂ → ℂ := fun z ↦
    ((Real.pi * lamB : ℝ) : ℂ) * ((mCoeff : ℂ) + (ω : ℂ) * z ^ ((2 / α : ℝ) : ℂ))
  let lhs : ℂ → ℂ := fun z ↦
    ((Real.pi * lamB : ℝ) : ℂ) *
      ∫ y in Ioi (0 : ℝ),
        Complex.exp (-((η : ℂ) * z) * ((y ^ (α / 2) : ℝ) : ℂ) - Bfn z * (y : ℂ))
  let rhs : ℂ → ℂ := fun z ↦
    ((mCoeff : ℂ) + (ω : ℂ) * z ^ ((2 / α : ℝ) : ℂ))⁻¹ *
      nomaFoxH α c₀ (((η : ℂ) * z) * (Bfn z) ^ (-(α / 2 : ℂ)))
  have hreal : ∀ r : ℝ, 0 < r → lhs (r : ℂ) = rhs (r : ℂ) := by
    intro r hr
    let b₀ : ℝ := Real.pi * lamB * (mCoeff + ω * r ^ (2 / α))
    have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
    have hB_eq : Bfn (r : ℂ) = (b₀ : ℂ) := by
      dsimp [Bfn, b₀]; rw [← Complex.ofReal_cpow hr.le]; push_cast; rfl
    have hcongr : EqOn
        (fun y : ℝ ↦ Complex.exp (-((η : ℂ) * (r : ℂ)) * ((y ^ (α / 2) : ℝ) : ℂ) -
          Bfn (r : ℂ) * (y : ℂ)))
        (fun y : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) - 1) * Complex.exp (-(b₀ : ℂ) * (y : ℂ)) *
          Hypergeometric.foxHReal 1 0 ![] ![] ![0] ![1] c₀ ((η * r) * y ^ (α / 2)))
        (Ioi 0) := fun y (hy : 0 < y) ↦ by
      dsimp only
      rw [hB_eq, sub_self, Complex.cpow_zero, one_mul,
        Hypergeometric.foxH_zero_one_one_zero_eq_exp_neg hc₀ (by positivity), ← Complex.exp_add]
      congr 1; push_cast; ring
    have hint := Hypergeometric.integral_Ioi_exp_neg_mul_foxHReal_ofReal
      (foxH_zero_one_isFoxHStrip hc₀) hb₀ (by positivity : 0 < η * r)
      (by linarith : 0 < α / 2) (w := 1) (by
        simp only [Complex.one_re]
        have := (lt_div_iff₀ (by linarith : 0 < α)).mp hc₁; linarith)
    dsimp [lhs, rhs]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint, hB_eq,
      show Fin.cons ((1 : ℂ) - 1) ![] = ![0] by ext i; fin_cases i; simp,
      show Fin.cons (α / 2) ![] = ![α / 2] by ext i; fin_cases i; simp,
      Hypergeometric.foxHReal_def, ← nomaFoxH_def]
    have hpref : ((Real.pi * lamB : ℝ) : ℂ) * (b₀ : ℂ) ^ (-(1 : ℂ)) =
        ((mCoeff : ℂ) + (ω : ℂ) * (r : ℂ) ^ ((2 / α : ℝ) : ℂ))⁻¹ := by
      rw [Complex.cpow_neg_one, ← Complex.ofReal_cpow hr.le]
      have hpi0 : (Real.pi : ℂ) * (lamB : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          (Complex.ofReal_ne_zero.mpr hlam.ne')
      dsimp [b₀]; push_cast; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hpi0, one_mul]
    have harg_eq : (((η * r * b₀ ^ (-(α / 2)) : ℝ) : ℂ)) =
        ((η : ℂ) * (r : ℂ)) * (b₀ : ℂ) ^ (-(α / 2 : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hb₀.le, Complex.ofReal_neg]
      push_cast; rfl
    rw [← mul_assoc, hpref, harg_eq]
  have hBfn_diff : DifferentiableOn ℂ Bfn U := fun z hz ↦
    ((((((hasDerivAt_id z).cpow_const (c := ((2 / α : ℝ) : ℂ))
      (Or.inl hz)).differentiableAt).const_mul (ω : ℂ)).const_add (mCoeff : ℂ)).const_mul
      ((Real.pi * lamB : ℝ) : ℂ)).differentiableWithinAt
  have hlhs_diff : DifferentiableOn ℂ lhs U := by
    intro z₀ hz₀
    have hz₀_re : 0 < z₀.re := hz₀
    let ε : ℝ := z₀.re / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hball_re : ∀ z ∈ Metric.ball z₀ ε, z₀.re / 2 < z.re := fun z hz ↦ by
      have hdist : ‖z - z₀‖ < z₀.re / 2 := by simpa [dist_eq_norm, ε] using Metric.mem_ball.mp hz
      have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by simpa using Complex.abs_re_le_norm (z - z₀)
      linarith [(abs_lt.mp (lt_of_le_of_lt hre hdist)).1]
    have hball_U : Metric.ball z₀ ε ⊆ U := fun z hz ↦ by
      change 0 < z.re; linarith [hball_re z hz]
    let c₁ : ℝ := Real.pi * lamB * mCoeff
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
    let B' : ℂ → ℂ := fun z ↦
      ((Real.pi * lamB : ℝ) : ℂ) *
        ((ω : ℂ) * (((2 / α : ℝ) : ℂ) * z ^ (((2 / α : ℝ) : ℂ) - 1)))
    have hB_deriv : ∀ z ∈ Metric.ball z₀ ε, HasDerivAt Bfn (B' z) z := fun z hz ↦ by
      simpa [Bfn, B'] using
        ((((hasDerivAt_id z).cpow_const (c := ((2 / α : ℝ) : ℂ)) (Or.inl (hball_U hz))).const_mul
          (ω : ℂ)).const_add (mCoeff : ℂ)).const_mul ((Real.pi * lamB : ℝ) : ℂ)
    let M_B : ℝ := (Real.pi * lamB) * ω * (2 / α) * (z₀.re / 2) ^ (2 / α - 1)
    have hB'_le : ∀ z ∈ Metric.ball z₀ ε, ‖B' z‖ ≤ M_B := fun z hz ↦ by
      have hz_norm : z₀.re / 2 ≤ ‖z‖ := le_trans (hball_re z hz).le (Complex.re_le_norm z)
      dsimp [B', M_B]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi * lamB), Real.norm_of_nonneg hω,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 / α),
        Complex.norm_cpow_of_ne_zero (Complex.ne_zero_of_re_pos (hball_U hz))]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.sub_im,
        Complex.ofReal_im, Complex.one_im, sub_self, mul_zero, Real.exp_zero, div_one]
      have hexp_np : 2 / α - 1 ≤ 0 := by linarith [(div_lt_one (by linarith : 0 < α)).mpr hα]
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < z₀.re / 2) hz_norm hexp_np
      have : 0 ≤ Real.pi * lamB * ω * (2 / α) := by positivity
      calc Real.pi * lamB * (ω * (2 / α * ‖z‖ ^ (2 / α - 1)))
          = (Real.pi * lamB * ω * (2 / α)) * ‖z‖ ^ (2 / α - 1) := by ring
        _ ≤ (Real.pi * lamB * ω * (2 / α)) * (z₀.re / 2) ^ (2 / α - 1) := by gcongr
    let F : ℂ → ℝ → ℂ := fun z y ↦
      Complex.exp (-((η : ℂ) * z) * ((y ^ (α / 2) : ℝ) : ℂ) - Bfn z * (y : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z y ↦
      (-((η : ℂ) * ((y ^ (α / 2) : ℝ) : ℂ)) - B' z * (y : ℂ)) * F z y
    let bound : ℝ → ℝ := fun y ↦ (η * y ^ (α / 2) + M_B * y) * Real.exp (-c₁ * y)
    have hbound_int : IntegrableOn bound (Ioi 0) := by
      have h12 : IntegrableOn (fun y : ℝ ↦ η * (y ^ (α / 2) * Real.exp (-c₁ * y)) +
          M_B * (y ^ (1 : ℝ) * Real.exp (-c₁ * y))) (Ioi 0) :=
        ((integrableOn_rpow_mul_exp_neg_Ioi (p := α / 2) (by linarith) hc₁_pos).const_mul η).add
          ((integrableOn_rpow_mul_exp_neg_Ioi (p := 1) (by linarith) hc₁_pos).const_mul M_B)
      exact h12.congr_fun (fun y _ ↦ by dsimp only [bound]; rw [Real.rpow_one]; ring)
        measurableSet_Ioi
    have hF_norm_le : ∀ z ∈ U, ∀ y ∈ Ioi (0 : ℝ), ‖F z y‖ ≤ Real.exp (-c₁ * y) := by
      intro z hz y (hy : 0 < y)
      dsimp [F]; rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hBre : c₁ ≤ (Bfn z).re := re_nomaB_ge hα hlam hω hz
      have hre_eq : (-((η : ℂ) * z) * ((y ^ (α / 2) : ℝ) : ℂ) - Bfn z * (y : ℂ)).re =
          -(η * z.re * y ^ (α / 2)) - (Bfn z).re * y := by
        simp [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre_eq]
      have hz_re : 0 < z.re := hz
      have hterm_nn : 0 ≤ η * z.re * y ^ (α / 2) := by positivity
      nlinarith
    have hcont_rpow : ContinuousOn (fun y : ℝ ↦ ((y ^ (α / 2) : ℝ) : ℂ)) (Ioi 0) :=
      fun y (hy : 0 < y) ↦ (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const y (α / 2) (Or.inl hy.ne'))).continuousWithinAt
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hε] with z _
      exact (Complex.continuous_exp.comp_continuousOn ((continuousOn_const.mul hcont_rpow).sub
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))).aestronglyMeasurable
        measurableSet_Ioi
    have hF_int : IntegrableOn (F z₀) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi hc₁_pos).mono' hF_meas.self_of_nhds
        ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hF_norm_le z₀ hz₀ y hy)
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) :=
      (((continuousOn_const.mul hcont_rpow).neg.sub
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)).aestronglyMeasurable
          measurableSet_Ioi).mul hF_meas.self_of_nhds
    have hbound_le : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ∀ z ∈ Metric.ball z₀ ε,
        ‖F' z y‖ ≤ bound y :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) z hz ↦ by
        dsimp [F', bound]; rw [norm_mul]
        have h1 : ‖-((η : ℂ) * ((y ^ (α / 2) : ℝ) : ℂ)) - B' z * (y : ℂ)‖ ≤
            η * y ^ (α / 2) + M_B * y :=
          calc _ ≤ ‖-((η : ℂ) * ((y ^ (α / 2) : ℝ) : ℂ))‖ + ‖B' z * (y : ℂ)‖ := norm_sub_le _ _
            _ = η * y ^ (α / 2) + ‖B' z‖ * y := by
                rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Complex.norm_real, Real.norm_of_nonneg hη.le,
                  Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), Real.norm_of_nonneg hy.le]
            _ ≤ η * y ^ (α / 2) + M_B * y := by gcongr; exact hB'_le z hz
        exact mul_le_mul h1 (hF_norm_le z (hball_U hz) y hy) (norm_nonneg _) (by positivity)
    have hdiff : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ∀ z ∈ Metric.ball z₀ ε,
        HasDerivAt (fun w ↦ F w y) (F' z y) z :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y _ z hz ↦ by
        have h1 : HasDerivAt (fun w : ℂ ↦ -((η : ℂ) * w) * ((y ^ (α / 2) : ℝ) : ℂ))
            (-((η : ℂ) * ((y ^ (α / 2) : ℝ) : ℂ))) z := by
          simpa using ((hasDerivAt_id z).const_mul (η : ℂ)).neg.mul_const ((y ^ (α / 2) : ℝ) : ℂ)
        simpa [F, F', mul_comm] using (h1.sub ((hB_deriv z hz).mul_const (y : ℂ))).cexp
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε)
      hF_meas hF_int hF'_meas hbound_le hbound_int hdiff
    exact ((hres.2.const_mul ((Real.pi * lamB : ℝ) : ℂ)).differentiableAt).differentiableWithinAt
  have hrhs_diff : DifferentiableOn ℂ rhs U := by
    intro z hz
    have h1 : DifferentiableWithinAt ℂ
        (fun w : ℂ ↦ ((mCoeff : ℂ) + (ω : ℂ) * w ^ ((2 / α : ℝ) : ℂ))⁻¹) U z := by
      have hd := ((((hasDerivAt_id z).cpow_const (c := ((2 / α : ℝ) : ℂ))
        (Or.inl hz)).differentiableAt.const_mul (ω : ℂ)).const_add (mCoeff : ℂ))
      have hne : ((mCoeff : ℂ) + (ω : ℂ) * z ^ ((2 / α : ℝ) : ℂ)) ≠ 0 :=
        Complex.ne_zero_of_re_pos (lt_of_lt_of_le hm (re_add_omega_cpow_ge hα hω hz))
      exact (hd.inv hne).differentiableWithinAt
    have hB_slit : Bfn z ∈ Complex.slitPlane :=
      Or.inl (lt_of_lt_of_le (by positivity) (re_nomaB_ge hα hlam hω hz))
    have hpow_diff : DifferentiableWithinAt ℂ
        (fun w : ℂ ↦ ((η : ℂ) * w) * (Bfn w) ^ (-(α / 2 : ℂ))) U z :=
      (differentiableWithinAt_id.const_mul (η : ℂ)).mul
        (((hasDerivAt_id (Bfn z)).cpow_const (c := -(α / 2 : ℂ))
          hB_slit).differentiableAt.comp_differentiableWithinAt z (hBfn_diff z hz))
    have hz_slit : ((η : ℂ) * z) * (Bfn z) ^ (-(α / 2 : ℂ)) ∈ Complex.slitPlane :=
      Or.inl (re_nomaFoxH_arg_pos hα hη hlam hm hω hz)
    exact h1.mul (((differentiableOn_nomaFoxH hα hc₀ hc₁).differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds hz_slit)).comp_differentiableWithinAt z hpow_diff)
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), lhs z = rhs z := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro S hS
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hball ?_, hreal (1 + ε / 2) (by linarith), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  exact (hlhs_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hrhs_diff.analyticOnNhd hU_open) hU_preconn (by change 0 < (1 : ℂ).re; simp) hfreq hs

/-- Interference-limited limit (`η = σ² / P → 0⁺`) of the master distance Laplace integral
via Dominated Convergence. -/
theorem tendsto_integral_Ioi_exp_neg_rpow_interferenceLimited
    {α lamB mCoeff ω : ℝ} {s : ℂ}
    (hα : 2 < α) (hlam : 0 < lamB) (hm : 0 < mCoeff) (hω : 0 ≤ ω) (hs : 0 < s.re) :
    let B : ℂ := ((Real.pi * lamB : ℝ) : ℂ) * ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))
    Tendsto
      (fun η : ℝ ↦ ((Real.pi * lamB : ℝ) : ℂ) *
        ∫ y in Ioi (0 : ℝ),
          Complex.exp (-((η : ℂ) * s) * ((y ^ (α / 2) : ℝ) : ℂ) - B * (y : ℂ)))
      (𝓝[>] 0)
      (𝓝 ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))⁻¹) := by
  intro B
  have hB_re : 0 < B.re := lt_of_lt_of_le (by positivity) (re_nomaB_ge hα hlam hω hs)
  have hB0 : B ≠ 0 := Complex.ne_zero_of_re_pos hB_re
  have hpi0 : ((Real.pi * lamB : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hcont_rpow : ContinuousOn (fun y : ℝ ↦ ((y ^ (α / 2) : ℝ) : ℂ)) (Ioi 0) :=
    fun y (hy : 0 < y) ↦ (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const y (α / 2) (Or.inl hy.ne'))).continuousWithinAt
  have hlim_int : Tendsto
      (fun η : ℝ ↦ ∫ y in Ioi (0 : ℝ),
        Complex.exp (-((η : ℂ) * s) * ((y ^ (α / 2) : ℝ) : ℂ) - B * (y : ℂ)))
      (𝓝[>] 0) (𝓝 (∫ y in Ioi (0 : ℝ), Complex.exp (-B * (y : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ Real.exp (-B.re * y)) ?_ ?_ (integrableOn_exp_neg_Ioi hB_re) ?_
    · filter_upwards [self_mem_nhdsWithin] with η _
      exact (Complex.continuous_exp.comp_continuousOn ((continuousOn_const.mul hcont_rpow).sub
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      refine (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦ ?_
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (-((η : ℂ) * s) * ((y ^ (α / 2) : ℝ) : ℂ) - B * (y : ℂ)).re =
          -(η * s.re * y ^ (α / 2)) - B.re * y := by
        simp [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
      have : 0 ≤ η * s.re * y ^ (α / 2) := by positivity
      linarith
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun y _ ↦ ?_
      have hcont : Continuous fun η : ℝ ↦
          Complex.exp (-((η : ℂ) * s) * ((y ^ (α / 2) : ℝ) : ℂ) - B * (y : ℂ)) := by fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hval : ∫ y in Ioi (0 : ℝ), Complex.exp (-B * (y : ℂ)) = B⁻¹ := by
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun y : ℝ ↦ -B⁻¹ * Complex.exp (-B * (y : ℂ)))
      (f' := fun y : ℝ ↦ Complex.exp (-B * (y : ℂ))) (a := 0) (m := 0)
      (fun y _ ↦ (((by simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-B) :
        HasDerivAt (fun x : ℝ ↦ -B * (x : ℂ)) (-B) y).cexp).const_mul (-B⁻¹)).congr_deriv
        (by field_simp [hB0]))
      ((integrableOn_exp_neg_Ioi hB_re).mono' (by fun_prop)
        ((ae_restrict_mem measurableSet_Ioi).mono fun y _ ↦ by
          rw [Complex.norm_exp]
          simp [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]))
      (by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun y : ℝ ↦ ‖-B⁻¹ * Complex.exp (-B * (y : ℂ))‖) =
            fun y : ℝ ↦ ‖B⁻¹‖ * Real.exp (-B.re * y) := by
          ext y; rw [norm_mul, norm_neg, Complex.norm_exp]
          simp [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hnorm]
        have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-B.re * y)) atTop (𝓝 0) := by
          simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 B.re hB_re
        simpa using hexp0.const_mul ‖B⁻¹‖)
    simpa using h1
  rw [hval] at hlim_int
  have hmul := hlim_int.const_mul ((Real.pi * lamB : ℝ) : ℂ)
  rwa [show ((Real.pi * lamB : ℝ) : ℂ) * B⁻¹ =
      ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))⁻¹ by
    dsimp [B]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hpi0, one_mul]] at hmul

/-- Interference-limited limit of the Fox's H-function factor:
`nomaFoxH α c₀ ((η * s) * B ^ (-α / 2)) → 1` as `η → 0⁺`. -/
theorem tendsto_nomaFoxH_zero {α c₀ lamB mCoeff ω : ℝ} {s : ℂ}
    (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α)
    (hlam : 0 < lamB) (hm : 0 < mCoeff) (hω : 0 ≤ ω) (hs : 0 < s.re) :
    let B : ℂ := ((Real.pi * lamB : ℝ) : ℂ) * ((mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))
    Tendsto
      (fun η : ℝ ↦ nomaFoxH α c₀ (((η : ℂ) * s) * B ^ (-(α / 2 : ℂ))))
      (𝓝[>] 0) (𝓝 1) := by
  intro B
  let D : ℂ := (mCoeff : ℂ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ)
  have hD0 : D ≠ 0 :=
    Complex.ne_zero_of_re_pos (lt_of_lt_of_le hm (re_add_omega_cpow_ge hα hω hs))
  have hlim := (tendsto_integral_Ioi_exp_neg_rpow_interferenceLimited hα hlam hm hω hs).const_mul D
  rw [mul_inv_cancel₀ hD0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [integral_Ioi_exp_neg_rpow_sub_mul_eq_nomaFoxH hα hc₀ hc₁ hη hlam hm hω hs]
  dsimp [D]; rw [← mul_assoc, mul_inv_cancel₀ hD0, one_mul]

/-! ### 3. General Order-Statistic Distance Transform & Theorems 1–4 -/

private lemma integral_sum_range_aux {μ : Measure ℝ} {f : ℕ → ℝ → ℂ} :
    ∀ m, (∀ i < m, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ Finset.range m, f i x) μ ∧
        ∫ x, (∑ i ∈ Finset.range m, f i x) ∂μ = ∑ i ∈ Finset.range m, ∫ x, f i x ∂μ
  | 0, _ => by simp
  | m + 1, hf => by
    obtain ⟨hi, hI⟩ := integral_sum_range_aux m fun i h ↦ hf i (by omega)
    have hm := hf m (Nat.lt_succ_self m)
    have heq : (fun x ↦ ∑ i ∈ Finset.range (m + 1), f i x) =
        fun x ↦ (∑ i ∈ Finset.range m, f i x) + f m x := by ext x; exact Finset.sum_range_succ _ _
    rw [heq]; exact ⟨hi.add hm, by rw [integral_add hi hm, hI, Finset.sum_range_succ]⟩

private lemma tendsto_sum_range_aux {κ : Type*} {l : Filter κ} {f : ℕ → κ → ℂ} {g : ℕ → ℂ} :
    ∀ m, (∀ i < m, Tendsto (f i) l (𝓝 (g i))) →
      Tendsto (fun x ↦ ∑ i ∈ Finset.range m, f i x) l (𝓝 (∑ i ∈ Finset.range m, g i))
  | 0, _ => by simp [tendsto_const_nhds]
  | m + 1, hf => by
    simpa [Finset.sum_range_succ] using
      (tendsto_sum_range_aux m fun i h ↦ hf i (by omega)).add (hf m (Nat.lt_succ_self m))

private lemma sq_image_Ioi : (fun x : ℝ ↦ x ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext y; simp only [mem_image, mem_Ioi]
  exact ⟨by rintro ⟨x, hx, rfl⟩; positivity,
    fun hy ↦ ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩⟩

private lemma hasDerivWithinAt_sq_Ioi :
    ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * x) (Ioi 0) x := fun x _ ↦
  (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x).hasDerivWithinAt

private lemma integral_Ioi_mul_two_mul_comp_sq (f : ℝ → ℂ) :
    ∫ x in Ioi (0 : ℝ), ((2 * x : ℝ) : ℂ) * f (x ^ 2) = ∫ y in Ioi (0 : ℝ), f y := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hasDerivWithinAt_sq_Ioi
    (fun x hx y hy hxy ↦ by nlinarith [sq_nonneg (x - y), le_of_lt hx, le_of_lt hy]) f
  rw [sq_image_Ioi] at h; rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [abs_of_pos (by positivity : 0 < 2 * x), Complex.real_smul]

private lemma varphiDist_orderStat_voronoi_integral (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    {c lamB σEffSq P ω α : ℝ} {s : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hη : 0 < σEffSq / P) (hω : 0 ≤ ω)
    (hs : 0 < s.re) :
    varphiDist (orderStatMeasure n r hr hrn (voronoiDistanceMeasure c lamB))
        σEffSq P lamB ω α s =
      (c : ℂ) * (r : ℂ) * (Nat.choose n r : ℂ) *
        ∑ l ∈ Finset.range r,
          ((-1 : ℂ) ^ l * (Nat.choose (r - 1) l : ℂ)) *
            (((Real.pi * lamB : ℝ) : ℂ) *
              ∫ y in Ioi (0 : ℝ),
                Complex.exp
                  (-(((σEffSq / P : ℝ) : ℂ) * s) * ((y ^ (α / 2) : ℝ) : ℂ) -
                    (((Real.pi * lamB : ℝ) : ℂ) *
                      ((((n - r + l + 1 : ℕ) : ℝ) * c : ℝ) +
                        (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) * (y : ℂ))) := by
  let σ := rayleighScale c lamB
  have hσ : 0 < σ := rayleighScale_pos hc hlam
  have h2σ : 2 * σ ^ 2 = (c * lamB * Real.pi)⁻¹ := two_mul_rayleighScale_sq hc hlam
  rw [varphiDist_def, voronoiDistanceMeasure_def,
    orderStatMeasure_eq_withDensity_rayleigh n r hr hrn hσ]
  let g := orderStatPDFReal n r (rayleighPDFReal σ) (cdf (rayleighMeasure σ))
  have hg_meas : Measurable (fun x ↦ ENNReal.ofReal (g x)) := by
    have hF := (continuous_cdf_rayleighMeasure hσ).measurable
    have hf := measurable_rayleighPDFReal σ
    unfold g orderStatPDFReal; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hg_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let φe : ℝ → ℂ := fun x ↦ Complex.exp (-((σEffSq / P : ℝ) : ℂ) * ((x ^ α : ℝ) : ℂ) * s -
    ((Real.pi * lamB * ω * x ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ))
  have hcongr_top : (∫ x : ℝ, (ENNReal.ofReal (g x)).toReal • φe x) =
      ∫ x in Ioi (0 : ℝ), (g x : ℂ) * φe x := by
    rw [← setIntegral_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 by ext x; simp]
    have hint_all : Integrable fun x : ℝ ↦ (ENNReal.ofReal (g x)).toReal • φe x := by
      refine (integrable_orderStatPDFReal_rayleigh n r hσ).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · refine (hg_meas.ennreal_toReal.aestronglyMeasurable).smul ?_
        have hm1 : Measurable fun x : ℝ ↦ ((x ^ α : ℝ) : ℂ) :=
          Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const α)
        have hm2 : Measurable fun x : ℝ ↦ ((Real.pi * lamB * ω * x ^ 2 : ℝ) : ℂ) := by fun_prop
        exact (Complex.continuous_exp.measurable.comp
          (((measurable_const.mul hm1).mul measurable_const).sub
            (hm2.mul measurable_const))).aestronglyMeasurable
      · have hgx_nn := orderStatPDFReal_rayleigh_nonneg n r (σ := σ) x
        rw [norm_smul, ENNReal.toReal_ofReal hgx_nn, Real.norm_of_nonneg hgx_nn]
        by_cases hx : x ≤ 0
        · simp [orderStatPDFReal, rayleighPDFReal_of_nonpos hx]
        · push Not at hx
          have hexp_le : ‖φe x‖ ≤ 1 := by
            dsimp [φe]; rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_
            have hre_cpow : 0 < (s ^ ((2 / α : ℝ) : ℂ)).re := re_cpow_two_div_pos hα hs
            rw [show (-((σEffSq / P : ℝ) : ℂ) * ((x ^ α : ℝ) : ℂ) * s -
                ((Real.pi * lamB * ω * x ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ)).re =
                -(σEffSq / P * x ^ α * s.re) -
                  (Real.pi * lamB * ω * x ^ 2) * (s ^ ((2 / α : ℝ) : ℂ)).re by
              simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
                Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
                add_zero, neg_zero]; ring]
            have h1 : 0 ≤ σEffSq / P * x ^ α * s.re := by positivity
            have h2 : 0 ≤ Real.pi * lamB * ω * x ^ 2 * (s ^ ((2 / α : ℝ) : ℂ)).re := by positivity
            linarith
          simpa using mul_le_mul_of_nonneg_left hexp_le hgx_nn
    rw [setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1 h2) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero (fun x (hx : x ≤ 0) ↦ by
        have hgx0 : g x = 0 := orderStatPDFReal_rayleigh_zero n r hx; simp [hgx0]), zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (orderStatPDFReal_rayleigh_nonneg n r x), Complex.real_smul]
  rw [hcongr_top]
  let Bterm : ℕ → ℂ := fun l ↦
    ((Real.pi * lamB : ℝ) : ℂ) *
      ((((n - r + l + 1 : ℕ) : ℝ) * c : ℝ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))
  let Cterm : ℕ → ℂ := fun l ↦
    (c : ℂ) * (r : ℂ) * (Nat.choose n r : ℂ) *
      ((-1 : ℂ) ^ l * (Nat.choose (r - 1) l : ℂ)) * ((Real.pi * lamB : ℝ) : ℂ)
  let Eterm : ℕ → ℝ → ℂ := fun l y ↦
    Complex.exp (-(((σEffSq / P : ℝ) : ℂ) * s) * ((y ^ (α / 2) : ℝ) : ℂ) - Bterm l * (y : ℂ))
  have hexpand : EqOn
      (fun x : ℝ ↦ (g x : ℂ) *
        Complex.exp (-((σEffSq / P : ℝ) : ℂ) * ((x ^ α : ℝ) : ℂ) * s -
          ((Real.pi * lamB * ω * x ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ)))
      (fun x : ℝ ↦ ∑ l ∈ Finset.range r, Cterm l * (((2 * x : ℝ) : ℂ) * Eterm l (x ^ 2)))
      (Ioi 0) := fun x (hx : 0 < x) ↦ by
    have hpdf : rayleighPDFReal σ x =
        (2 * x) * (c * lamB * Real.pi) * Real.exp (-(c * lamB * Real.pi * x ^ 2)) := by
      rw [rayleighPDFReal_of_pos hσ hx]
      have hσ2 : σ ^ 2 = (2 * c * lamB * Real.pi)⁻¹ := by
        field_simp [hc.ne', hlam.ne', Real.pi_ne_zero] at h2σ ⊢; linarith
      rw [h2σ, hσ2, div_inv_eq_mul, div_inv_eq_mul]; ring_nf
    have hcdf : cdf (rayleighMeasure σ) x = 1 - Real.exp (-(c * lamB * Real.pi * x ^ 2)) := by
      rw [cdf_rayleighMeasure_of_nonneg hσ hx.le, h2σ, div_inv_eq_mul]; congr 2; ring
    have hbinom : (1 - Real.exp (-(c * lamB * Real.pi * x ^ 2))) ^ (r - 1) =
        ∑ l ∈ Finset.range r,
          (-1 : ℝ) ^ l * (Nat.choose (r - 1) l : ℝ) *
            (Real.exp (-(c * lamB * Real.pi * x ^ 2))) ^ l := by
      have h1 := add_pow (-Real.exp (-(c * lamB * Real.pi * x ^ 2))) (1 : ℝ) (r - 1)
      rw [show Finset.range (r - 1 + 1) = Finset.range r by congr 1; omega] at h1
      rw [show 1 - Real.exp (-(c * lamB * Real.pi * x ^ 2)) =
          -Real.exp (-(c * lamB * Real.pi * x ^ 2)) + 1 by ring, h1]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    have hx_rpow : (x ^ 2) ^ (α / 2) = x ^ α := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
    dsimp [g, orderStatPDFReal, Cterm, Eterm, Bterm]
    rw [hcdf, hpdf, show 1 - (1 - Real.exp (-(c * lamB * Real.pi * x ^ 2))) =
        Real.exp (-(c * lamB * Real.pi * x ^ 2)) by ring, hbinom,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hx_rpow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_ofNat]
    have hcombine :
        Complex.exp ((l : ℂ) * -((c : ℂ) * (lamB : ℂ) * (Real.pi : ℂ) * (x : ℂ) ^ 2)) *
          Complex.exp
            (((n - r : ℕ) : ℂ) * -((c : ℂ) * (lamB : ℂ) * (Real.pi : ℂ) * (x : ℂ) ^ 2)) *
          Complex.exp (-((c : ℂ) * (lamB : ℂ) * (Real.pi : ℂ) * (x : ℂ) ^ 2)) *
          Complex.exp (-((σEffSq / P : ℝ) : ℂ) * ((x ^ α : ℝ) : ℂ) * s -
            ((Real.pi : ℂ) * (lamB : ℂ) * (ω : ℂ) * (x : ℂ) ^ 2) * s ^ ((2 / α : ℝ) : ℂ)) =
        Complex.exp (-(((σEffSq / P : ℝ) : ℂ) * s) * ((x ^ α : ℝ) : ℂ) -
          (((Real.pi : ℂ) * (lamB : ℂ)) * ((((n - r + l + 1 : ℕ) : ℂ) * (c : ℂ)) +
            (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) * ((x : ℂ) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [show ((n - r + l + 1 : ℕ) : ℂ) = ((n - r : ℕ) : ℂ) + (l : ℂ) + 1 by push_cast; ring]
      ring
    rw [← hcombine]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hexpand]
  have hint_term : ∀ l ∈ Finset.range r,
      IntegrableOn (fun x : ℝ ↦ Cterm l * (((2 * x : ℝ) : ℂ) * Eterm l (x ^ 2))) (Ioi 0) := by
    intro l _
    refine Integrable.const_mul ?_ _
    have hm : 0 < ((n - r + l + 1 : ℕ) : ℝ) * c := by positivity
    have hBre : 0 < (Bterm l).re := lt_of_lt_of_le (by positivity) (re_nomaB_ge hα hlam hω hs)
    have hdom : IntegrableOn (fun x : ℝ ↦ (2 * x) * Real.exp (-(Bterm l).re * x ^ 2)) (Ioi 0) := by
      have h2 := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hasDerivWithinAt_sq_Ioi
        (fun x hx y hy hxy ↦ by nlinarith [sq_nonneg (x - y), le_of_lt hx, le_of_lt hy])
        (g := fun y : ℝ ↦ Real.exp (-(Bterm l).re * y))
      rw [sq_image_Ioi] at h2
      refine (h2.mp (integrableOn_exp_neg_Ioi hBre)).congr_fun
        (fun x (hx : 0 < x) ↦ by simp [abs_of_pos (by positivity : 0 < 2 * x)]) measurableSet_Ioi
    refine hdom.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      have h1 : ContinuousAt (fun z : ℝ ↦ (((z ^ 2) ^ (α / 2) : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const (x ^ 2) (α / 2) (Or.inl (by positivity))).comp
            (f := fun z : ℝ ↦ z ^ 2) (continuous_pow 2).continuousAt)
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt).mul
        (Complex.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul h1).sub
            (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
              (continuous_pow 2).continuousAt))))).continuousWithinAt
    · dsimp only [Eterm]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * x),
        Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hre : (-(((σEffSq / P : ℝ) : ℂ) * s) * (((x ^ 2) ^ (α / 2) : ℝ) : ℂ) -
          Bterm l * ((x ^ 2 : ℝ) : ℂ)).re =
          -(σEffSq / P * s.re * (x ^ 2) ^ (α / 2)) - (Bterm l).re * x ^ 2 := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.neg_im, mul_zero, zero_mul, sub_zero]; ring
      rw [hre]
      have : 0 ≤ σEffSq / P * s.re * (x ^ 2) ^ (α / 2) := by positivity
      linarith
  rw [(integral_sum_range_aux r fun l hl ↦ hint_term l (Finset.mem_range.mpr hl)).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_Ioi_mul_two_mul_comp_sq (Eterm l)]
  dsimp only [Cterm, Eterm, Bterm]; ring

private lemma varphiDist_orderStat_voronoi (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    {c lamB σEffSq P ω α c₀ : ℝ} {s : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α)
    (hσ : 0 < σEffSq) (hP : 0 < P) (hω : 0 ≤ ω) (hs : 0 < s.re) :
    varphiDist (orderStatMeasure n r hr hrn (voronoiDistanceMeasure c lamB))
        σEffSq P lamB ω α s =
      (c : ℂ) * (r : ℂ) * (Nat.choose n r : ℂ) *
        ∑ l ∈ Finset.range r,
          ((-1 : ℂ) ^ l * (Nat.choose (r - 1) l : ℂ)) *
            nomaFoxH α c₀
              ((((σEffSq / P : ℝ) : ℂ) * s) *
                (((Real.pi * lamB : ℝ) : ℂ) *
                  ((((n - r + l + 1 : ℕ) : ℝ) * c : ℝ) +
                    (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) ^ (-(α / 2 : ℂ))) /
            ((((n - r + l + 1 : ℕ) : ℝ) * c : ℝ) +
              (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ)) := by
  have hη : 0 < σEffSq / P := div_pos hσ hP
  rw [varphiDist_orderStat_voronoi_integral n r hr hrn hc hlam hα hη hω hs]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hm : 0 < ((n - r + l + 1 : ℕ) : ℝ) * c := by positivity
  rw [integral_Ioi_exp_neg_rpow_sub_mul_eq_nomaFoxH hα hc₀ hc₁ hη hlam hm hω hs]; ring

private lemma tendsto_varphiDist_orderStat_voronoi_interferenceLimited
    {ι : Type*} {l : Filter ι} {σEffSq P : ι → ℝ}
    (hlim : Tendsto (fun i ↦ σEffSq i / P i) l (𝓝[>] 0))
    (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    {c lamB ω α : ℝ} {s : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hω : 0 ≤ ω) (hs : 0 < s.re) :
    Tendsto
      (fun i ↦ varphiDist (orderStatMeasure n r hr hrn (voronoiDistanceMeasure c lamB))
        (σEffSq i) (P i) lamB ω α s)
      l
      (𝓝 ((c : ℂ) * (r : ℂ) * (Nat.choose n r : ℂ) *
        ∑ k ∈ Finset.range r,
          ((-1 : ℂ) ^ k * (Nat.choose (r - 1) k : ℂ)) /
            ((((n - r + k + 1 : ℕ) : ℝ) * c : ℝ) +
              (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ)))) := by
  let L : ℂ := (c : ℂ) * (r : ℂ) * (Nat.choose n r : ℂ) *
    ∑ k ∈ Finset.range r, ((-1 : ℂ) ^ k * (Nat.choose (r - 1) k : ℂ)) /
      ((((n - r + k + 1 : ℕ) : ℝ) * c : ℝ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))
  have hsum : Tendsto (fun η : ℝ ↦ (c : ℂ) * (r : ℂ) * (Nat.choose n r : ℂ) *
      ∑ k ∈ Finset.range r, ((-1 : ℂ) ^ k * (Nat.choose (r - 1) k : ℂ)) *
        (((Real.pi * lamB : ℝ) : ℂ) * ∫ y in Ioi (0 : ℝ), Complex.exp
          (-((η : ℂ) * s) * ((y ^ (α / 2) : ℝ) : ℂ) - (((Real.pi * lamB : ℝ) : ℂ) *
            ((((n - r + k + 1 : ℕ) : ℝ) * c : ℝ) + (ω : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) * (y : ℂ))))
      (𝓝[>] 0) (𝓝 L) := by
    refine Tendsto.const_mul _ (tendsto_sum_range_aux r fun k _ ↦ ?_)
    have hm : 0 < ((n - r + k + 1 : ℕ) : ℝ) * c := by positivity
    simpa [div_eq_mul_inv] using
      (tendsto_integral_Ioi_exp_neg_rpow_interferenceLimited hα hlam hm hω hs).const_mul
        ((-1 : ℂ) ^ k * (Nat.choose (r - 1) k : ℂ))
  have hη_lim : Tendsto (fun η : ℝ ↦ varphiDist (orderStatMeasure n r hr hrn
      (voronoiDistanceMeasure c lamB)) η 1 lamB ω α s) (𝓝[>] 0) (𝓝 L) :=
    hsum.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      simpa [div_one] using (varphiDist_orderStat_voronoi_integral n r hr hrn hc hlam hα
        (show 0 < η / 1 by simpa using hη) hω hs).symm
  exact (hη_lim.comp hlim).congr fun i ↦ by simp only [Function.comp_apply, varphiDist_def, div_one]

/-! ### 4. Theorem 1 (`the:rand`, eqs. (26) & (27)) — Random Grouping, Far User -/

/-- Theorem 1 (eq. (26)): Exact Fox's H-function representation of `φ_{k̃}(s)` for the far user
under the random NOMA grouping policy (`2` users per pair, far user is the `2`-nd order
statistic). -/
theorem theorem1_far_random {c lamB α c₀ σtkSq P ωtk : ℝ} {s : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α)
    (hσ : 0 < σtkSq) (hP : 0 < P) (hω : 0 ≤ ωtk) (hs : 0 < s.re) :
    varphiDist (orderStatMeasure 2 2 (by omega) (by omega) (voronoiDistanceMeasure c lamB))
        σtkSq P lamB ωtk α s =
      ((2 * c : ℝ) : ℂ) / ((c : ℂ) + (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ)) *
        nomaFoxH α c₀
          ((((σtkSq / P : ℝ) : ℂ) * s) *
            (((Real.pi * lamB : ℝ) : ℂ) *
              ((c : ℂ) + (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) ^ (-(α / 2 : ℂ))) -
      ((2 * c : ℝ) : ℂ) / (((2 * c : ℝ) : ℂ) + (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ)) *
        nomaFoxH α c₀
          ((((σtkSq / P : ℝ) : ℂ) * s) *
            (((Real.pi * lamB : ℝ) : ℂ) *
              (((2 * c : ℝ) : ℂ) + (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) ^ (-(α / 2 : ℂ))) := by
  rw [varphiDist_orderStat_voronoi 2 2 (by omega) (by omega) hc hlam hα hc₀ hc₁ hσ hP hω hs]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num; ring

/-- Theorem 1 (eq. (27)): Interference-limited limit (`σ_{k̃}² / P → 0⁺`) of `φ_{k̃}(s)` under
the random NOMA grouping policy. The limit is independent of the BS intensity `λ_b`. -/
theorem theorem1_far_random_interferenceLimited {ι : Type*} {l : Filter ι} {σtkSq P : ι → ℝ}
    (hlim : Tendsto (fun i ↦ σtkSq i / P i) l (𝓝[>] 0))
    {c lamB ωtk α : ℝ} {s : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hω : 0 ≤ ωtk) (hs : 0 < s.re) :
    Tendsto
      (fun i ↦ varphiDist
        (orderStatMeasure 2 2 (by omega) (by omega) (voronoiDistanceMeasure c lamB))
        (σtkSq i) (P i) lamB ωtk α s)
      l
      (𝓝 (((2 * c : ℝ) : ℂ) / ((c : ℂ) + (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ)) -
        ((2 * c : ℝ) : ℂ) / (((2 * c : ℝ) : ℂ) + (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ)))) := by
  have h := tendsto_varphiDist_orderStat_voronoi_interferenceLimited hlim 2 2 (by omega) (by omega)
    hc hlam hα hω hs
  convert h using 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num; ring

/-! ### 5. Theorem 2 (`the:disb`, eqs. (30) & (31)) — Distance-Based Grouping, Far User -/

/-- Theorem 2 (eq. (30)): Exact Fox's H-function representation of `φ_{k̃}(s)` for the far user
of rank `r_{k̃}` among `2 K` users under the distance-based NOMA grouping policy. -/
theorem theorem2_far_distance {K rtk : ℕ} (hrtk1 : 1 ≤ rtk) (hrtk2 : rtk ≤ 2 * K)
    {c lamB α c₀ σtkSq P ωtk : ℝ} {s : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α)
    (hσ : 0 < σtkSq) (hP : 0 < P) (hω : 0 ≤ ωtk) (hs : 0 < s.re) :
    varphiDist (orderStatMeasure (2 * K) rtk hrtk1 hrtk2 (voronoiDistanceMeasure c lamB))
        σtkSq P lamB ωtk α s =
      (c : ℂ) * (rtk : ℂ) * (Nat.choose (2 * K) rtk : ℂ) *
        ∑ l ∈ Finset.range rtk,
          ((-1 : ℂ) ^ l * (Nat.choose (rtk - 1) l : ℂ)) *
            nomaFoxH α c₀
              ((((σtkSq / P : ℝ) : ℂ) * s) *
                (((Real.pi * lamB : ℝ) : ℂ) *
                  ((((2 * K - rtk + l + 1 : ℕ) : ℝ) * c : ℝ) +
                    (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) ^ (-(α / 2 : ℂ))) /
            ((((2 * K - rtk + l + 1 : ℕ) : ℝ) * c : ℝ) +
              (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ)) :=
  varphiDist_orderStat_voronoi (2 * K) rtk hrtk1 hrtk2 hc hlam hα hc₀ hc₁ hσ hP hω hs

/-- Theorem 2 (eq. (31)): Interference-limited limit (`σ_{k̃}² / P → 0⁺`) of `φ_{k̃}(s)` under
the distance-based NOMA grouping policy. The limit is independent of the BS intensity `λ_b`. -/
theorem theorem2_far_distance_interferenceLimited {ι : Type*} {l : Filter ι} {σtkSq P : ι → ℝ}
    (hlim : Tendsto (fun i ↦ σtkSq i / P i) l (𝓝[>] 0))
    {K rtk : ℕ} (hrtk1 : 1 ≤ rtk) (hrtk2 : rtk ≤ 2 * K)
    {c lamB ωtk α : ℝ} {s : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hω : 0 ≤ ωtk) (hs : 0 < s.re) :
    Tendsto
      (fun i ↦ varphiDist
        (orderStatMeasure (2 * K) rtk hrtk1 hrtk2 (voronoiDistanceMeasure c lamB))
        (σtkSq i) (P i) lamB ωtk α s)
      l
      (𝓝 ((c : ℂ) * (rtk : ℂ) * (Nat.choose (2 * K) rtk : ℂ) *
        ∑ j ∈ Finset.range rtk,
          ((-1 : ℂ) ^ j * (Nat.choose (rtk - 1) j : ℂ)) /
            ((((2 * K - rtk + j + 1 : ℕ) : ℝ) * c : ℝ) +
              (ωtk : ℂ) * s ^ ((2 / α : ℝ) : ℂ)))) :=
  tendsto_varphiDist_orderStat_voronoi_interferenceLimited hlim (2 * K) rtk hrtk1 hrtk2
    hc hlam hα hω hs

/-! ### 6. Theorem 3 (eqs. (57) & (58)) — Random Grouping, Near User -/

/-- Theorem 3 (eq. (57)): Exact Fox's H-function representation of `φ_k(s + t)` for the near user
under the random NOMA grouping policy (`2` users per pair, near user is the `1`-st order
statistic). -/
theorem theorem3_near_random {c lamB α c₀ σkSq P ωk : ℝ} {s t : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α)
    (hσ : 0 < σkSq) (hP : 0 < P) (hω : 0 ≤ ωk) (hst : 0 < (s + t).re) :
    varphiDist (orderStatMeasure 2 1 (by omega) (by omega) (voronoiDistanceMeasure c lamB))
        σkSq P lamB ωk α (s + t) =
      ((2 * c : ℝ) : ℂ) /
          (((2 * c : ℝ) : ℂ) + (ωk : ℂ) * (s + t) ^ ((2 / α : ℝ) : ℂ)) *
        nomaFoxH α c₀
          ((((σkSq / P : ℝ) : ℂ) * (s + t)) *
            (((Real.pi * lamB : ℝ) : ℂ) *
              (((2 * c : ℝ) : ℂ) + (ωk : ℂ) * (s + t) ^ ((2 / α : ℝ) : ℂ))) ^ (-(α / 2 : ℂ))) := by
  rw [varphiDist_orderStat_voronoi 2 1 (by omega) (by omega) hc hlam hα hc₀ hc₁ hσ hP hω hst]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num; ring

/-- Theorem 3 (eq. (58)): Interference-limited limit (`σ_k² / P → 0⁺`) of `φ_k(s + t)` under
the random NOMA grouping policy. The limit is independent of the BS intensity `λ_b`. -/
theorem theorem3_near_random_interferenceLimited {ι : Type*} {l : Filter ι} {σkSq P : ι → ℝ}
    (hlim : Tendsto (fun i ↦ σkSq i / P i) l (𝓝[>] 0))
    {c lamB ωk α : ℝ} {s t : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hω : 0 ≤ ωk) (hst : 0 < (s + t).re) :
    Tendsto
      (fun i ↦ varphiDist
        (orderStatMeasure 2 1 (by omega) (by omega) (voronoiDistanceMeasure c lamB))
        (σkSq i) (P i) lamB ωk α (s + t))
      l
      (𝓝 (((2 * c : ℝ) : ℂ) /
        (((2 * c : ℝ) : ℂ) + (ωk : ℂ) * (s + t) ^ ((2 / α : ℝ) : ℂ)))) := by
  have h := tendsto_varphiDist_orderStat_voronoi_interferenceLimited hlim 2 1 (by omega) (by omega)
    hc hlam hα hω hst
  convert h using 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num; ring

/-! ### 7. Theorem 4 (`the:dis_k_t`, eq. (60)) — Distance-Based Grouping, Near User -/

/-- Theorem 4: Exact Fox's H-function representation of `φ_k(s + t)` for the near user of rank
`r_k < r_{k̃}` among `2 K` users under the distance-based NOMA grouping policy. -/
theorem theorem4_near_distance {K rk rtk : ℕ} (hrk1 : 1 ≤ rk) (hrk : rk < rtk)
    (hrtk2 : rtk ≤ 2 * K) {c lamB α c₀ σkSq P ωk : ℝ} {s t : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hc₀ : 0 < c₀) (hc₁ : c₀ < 2 / α)
    (hσ : 0 < σkSq) (hP : 0 < P) (hω : 0 ≤ ωk) (hst : 0 < (s + t).re) :
    varphiDist (orderStatMeasure (2 * K) rk hrk1 (by omega) (voronoiDistanceMeasure c lamB))
        σkSq P lamB ωk α (s + t) =
      (c : ℂ) * (rk : ℂ) * (Nat.choose (2 * K) rk : ℂ) *
        ∑ l ∈ Finset.range rk,
          ((-1 : ℂ) ^ l * (Nat.choose (rk - 1) l : ℂ)) *
            nomaFoxH α c₀
              ((((σkSq / P : ℝ) : ℂ) * (s + t)) *
                (((Real.pi * lamB : ℝ) : ℂ) *
                  ((((2 * K - rk + l + 1 : ℕ) : ℝ) * c : ℝ) +
                    (ωk : ℂ) * (s + t) ^ ((2 / α : ℝ) : ℂ))) ^ (-(α / 2 : ℂ))) /
            ((((2 * K - rk + l + 1 : ℕ) : ℝ) * c : ℝ) +
              (ωk : ℂ) * (s + t) ^ ((2 / α : ℝ) : ℂ)) :=
  varphiDist_orderStat_voronoi (2 * K) rk hrk1 (by omega) hc hlam hα hc₀ hc₁ hσ hP hω hst

/-- Theorem 4 (eq. (60)): Interference-limited limit (`σ_k² / P → 0⁺`) of `φ_k(s + t)` under
the distance-based NOMA grouping policy. The limit is independent of the BS intensity `λ_b`. -/
theorem theorem4_near_distance_interferenceLimited {ι : Type*} {l : Filter ι} {σkSq P : ι → ℝ}
    (hlim : Tendsto (fun i ↦ σkSq i / P i) l (𝓝[>] 0))
    {K rk rtk : ℕ} (hrk1 : 1 ≤ rk) (hrk : rk < rtk) (hrtk2 : rtk ≤ 2 * K)
    {c lamB ωk α : ℝ} {s t : ℂ}
    (hc : 0 < c) (hlam : 0 < lamB) (hα : 2 < α) (hω : 0 ≤ ωk) (hst : 0 < (s + t).re) :
    Tendsto
      (fun i ↦ varphiDist
        (orderStatMeasure (2 * K) rk hrk1 (by omega) (voronoiDistanceMeasure c lamB))
        (σkSq i) (P i) lamB ωk α (s + t))
      l
      (𝓝 ((c : ℂ) * (rk : ℂ) * (Nat.choose (2 * K) rk : ℂ) *
        ∑ j ∈ Finset.range rk,
          ((-1 : ℂ) ^ j * (Nat.choose (rk - 1) j : ℂ)) /
            ((((2 * K - rk + j + 1 : ℕ) : ℝ) * c : ℝ) +
              (ωk : ℂ) * (s + t) ^ ((2 / α : ℝ) : ℂ)))) :=
  tendsto_varphiDist_orderStat_voronoi_interferenceLimited hlim (2 * K) rk hrk1 (by omega)
    hc hlam hα hω hst

end Papers.arxiv_2209_11390

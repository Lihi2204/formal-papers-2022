module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v2,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12500.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_12500.QInterval

/-!
# Upper Bound for Sawin's Question and Sharpness Witnesses (`arxiv-2212.12500`)

Formalization of the sharpness and upper-bound analysis for Sawin's entropy inequality in
Cambie (2022), `arXiv:2212.12500v2`, under standard Lean axioms.

## Main declarations

* `sawinGap_eq_zero_of_zero_one`: equality holds in Sawin's inequality for every `{0, 1}`-valued
  random variable and every mixture parameter `α`.
* `cambieRootFn`, `exists_root_b₁`, `exists_root_b₂`, `cambieRootFn_strictMonoOn`: Cambie's root
  function `h(x)(2 - h(x)) - h(2x - x²)` and certified enclosures of its two roots `b₁` and `b₂`
  in `(0, 1)`.
* `aOfRoot`, `cOfRoot`, `alphaOpt`, `cOfRoot_gt_38234553`, `cOfRoot_lt_38234554`, `cOfRoot_gt_c₀`,
  `alphaOpt_mem_Icc`: optimal atomic weight `a = (1 - h(b)) / (2 - h(b))`, expectation threshold
  `c = a + (1 - a)b ∈ (0.38234553, 0.38234554)` (`> c₀`), and optimal mixture parameter
  `alphaOpt b₂ = g₁'(b₂) / (g₁'(b₂) - g₂'(b₂)) ∈ [0.0356068, 0.0356072]` at the larger root `b₂`.
* `cambieProdMeasure`, `cambieRVP`, `cambieRVQ`, `cambieRVR`, `sawinGap_cambieProdMeasure`,
  `sawinGap_eq_zero_at_root`: explicit product probability space on `Fin 3 × Fin 3` realizing
  independent `(p, q)` and maximally negatively correlated `(p, r)` (`Pr(p = r = 1) = 0`), with
  vanishing Sawin gap for all `α : ℝ` at `(aOfRoot b₂, b₂)`.
* `not_sawinInequality_of_gt_cOpt`, `not_discreteSawinInequality_of_gt_cOpt`: local perturbation
  `a = aOfRoot b₂ + ε` refutes `SawinInequality α c` and `DiscreteSawinInequality α c` for every
  `c > cOfRoot b₂` and every `α ∈ [0, 1]`.
* `not_sawinInequality_alpha_one_quarter`, `not_sawinInequality_alpha_zero`: endpoint
  counterexamples at `α = 1` (`b = 1 / 4`, `E[p] < 0.37 < (3 - √5) / 2 < c₀`) and `α = 0`
  (`b = (3 - √5) / 2`, `E[p] < c₀`), showing that a nontrivial convex combination `α ∈ (0, 1)` is
  necessary.

## Source correspondence

* `main.tex:112`: `sawinGap_eq_zero_of_zero_one`.
* `main.tex:234-249`: `cambieRootFn`, `exists_root_b₁`,
  `exists_root_b₂`, `aOfRoot`, `cOfRoot`, `cOfRoot_gt_c₀`, `cOfRoot_lt_38234554`,
  `sawinGap_eq_zero_at_root`, `not_sawinInequality_of_gt_cOpt`,
  `not_discreteSawinInequality_of_gt_cOpt`.
* `main.tex:247`: `not_sawinInequality_alpha_one_quarter`,
  `not_sawinInequality_alpha_one_gilmer`, `not_sawinInequality_alpha_zero`.
* `main.tex:269-278`: `alphaOpt`, `alphaOpt_mem_Icc`, `alphaOpt_k_deriv_eq_zero`.
-/

public section

namespace Papers.arxiv_2212_12500

open MeasureTheory ProbabilityTheory

section ZeroOneEquality

lemma sawinIndepArg_mem_zero_one {x y : ℝ} (hx : x ∈ ({0, 1} : Set ℝ))
    (hy : y ∈ ({0, 1} : Set ℝ)) : sawinIndepArg x y ∈ ({0, 1} : Set ℝ) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

lemma sawinDepArg_mem_zero_one {x y : ℝ} (hx : x ∈ ({0, 1} : Set ℝ))
    (hy : y ∈ ({0, 1} : Set ℝ)) : sawinDepArg x y ∈ ({0, 1} : Set ℝ) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [sawinDepArg_def]
  · simp [sawinDepArg_one_right (zero_le_one' ℝ)]
  · simp [sawinDepArg_one_left (zero_le_one' ℝ)]
  · simp [sawinDepArg_one_left (le_refl (1 : ℝ))]

private lemma binEntropy₂_eq_zero_of_mem_zero_one {x : ℝ} (hx : x ∈ ({0, 1} : Set ℝ)) :
    binEntropy₂ x = 0 := by
  rcases hx with rfl | rfl <;> simp

private lemma ae_mem_zero_one_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : Ω → ℝ} (hp : ∀ ω, p ω ∈ ({0, 1} : Set ℝ)) (hpq : IdentDistrib p q P P) :
    ∀ᵐ ω ∂P, q ω ∈ ({0, 1} : Set ℝ) := by
  let s : Set ℝ := {0, 1}
  have hs : MeasurableSet sᶜ :=
    (MeasurableSet.union (measurableSet_singleton 0) (measurableSet_singleton 1)).compl
  rw [ae_iff]
  change P (q ⁻¹' sᶜ) = 0
  have hmap_q : (P.map q) sᶜ = P (q ⁻¹' sᶜ) :=
    Measure.map_apply_of_aemeasurable hpq.aemeasurable_snd hs
  have hmap_p : (P.map p) sᶜ = P (p ⁻¹' sᶜ) :=
    Measure.map_apply_of_aemeasurable hpq.aemeasurable_fst hs
  have hemp : p ⁻¹' sᶜ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ hω (hp ω)
  rw [← hmap_q, ← hpq.map_eq, hmap_p, hemp, measure_empty]

/-- For any `{0, 1}`-valued random variable `p` and identically distributed `q` and `r`, Sawin's
entropy gap vanishes identically for every parameter `α`. -/
theorem sawinGap_eq_zero_of_zero_one (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q r : Ω → ℝ} (hp : ∀ ω, p ω ∈ ({0, 1} : Set ℝ))
    (hpq : IdentDistrib p q P P) (hpr : IdentDistrib p r P P) :
    sawinGap α P p q r = 0 := by
  have hq_ae := ae_mem_zero_one_of_identDistrib hp hpq
  have hr_ae := ae_mem_zero_one_of_identDistrib hp hpr
  have hindep_zero : ∫ ω, binEntropy₂ (sawinIndepArg (p ω) (q ω)) ∂P = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hq_ae] with ω hqω
    exact binEntropy₂_eq_zero_of_mem_zero_one (sawinIndepArg_mem_zero_one (hp ω) hqω)
  have hdep_zero : ∫ ω, binEntropy₂ (sawinDepArg (p ω) (r ω)) ∂P = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hr_ae] with ω hrω
    exact binEntropy₂_eq_zero_of_mem_zero_one (sawinDepArg_mem_zero_one (hp ω) hrω)
  have hp_zero : ∫ ω, binEntropy₂ (p ω) ∂P = 0 := by
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun ω ↦ binEntropy₂_eq_zero_of_mem_zero_one (hp ω)
  rw [sawinGap_def, hindep_zero, hdep_zero, hp_zero]
  ring

end ZeroOneEquality

section NumericalEntropyHelpers

private lemma log_two_enclosure_13 :
    (3465735902799 / 5000000000000 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (11090354889 / 16000000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 12
  have hdiv : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [hdiv] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  constructor <;> linarith

private lemma binEntropy_eq_neg_sum (p : ℝ) :
    Real.binEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  ring

private lemma log_scaled_bounds {y : ℝ} (k : ℤ) (n : ℕ) (hk : k ≤ 0)
    (hm1 : 1 ≤ y * (2 : ℝ) ^ (-k)) :
    let m := y * (2 : ℝ) ^ (-k)
    let x := (m - 1) / (m + 1)
    (k : ℝ) * (11090354889 / 16000000000 : ℝ) +
        2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ Real.log y ∧
      Real.log y ≤
        (k : ℝ) * (3465735902799 / 5000000000000 : ℝ) +
          2 * ((∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
            x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_enclosure_13
  set m := y * (2 : ℝ) ^ (-k) with hm_def
  set x := (m - 1) / (m + 1) with hx_def
  have hm_pos : 0 < m := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by rw [hx_def, div_lt_one (by linarith)]; linarith
  have h1x : (1 + x) / (1 - x) = m := by
    rw [hx_def]; have hm_ne : m + 1 ≠ 0 := by linarith
    field_simp [hm_ne]; ring
  have hy_eq : y = (2 : ℝ) ^ k * m := by
    rw [hm_def, ← mul_assoc, mul_comm ((2 : ℝ) ^ k) y, mul_assoc,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
  have hlog : Real.log y = (k : ℝ) * Real.log 2 + Real.log m := by
    rw [hy_eq, Real.log_mul (zpow_ne_zero _ (by norm_num)) hm_pos.ne', Real.log_zpow]
  have hser_lo := Real.sum_range_le_log_div hx0 hx1 n
  have hser_hi := Real.log_div_le_sum_range_add hx0 hx1 n
  rw [h1x] at hser_lo hser_hi
  have hk_real : (k : ℝ) ≤ 0 := Int.cast_nonpos.2 hk
  have hkl_lo : (k : ℝ) * (11090354889 / 16000000000 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonpos_left hl2_hi hk_real
  have hkl_hi : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (3465735902799 / 5000000000000 : ℝ) :=
    mul_le_mul_of_nonpos_left hl2_lo hk_real
  rw [hlog]
  exact ⟨by linarith, by linarith⟩

private lemma binEntropy₂_ge_of_scales (p r : ℝ) (kp kq : ℤ) (n : ℕ)
    (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hkp : kp ≤ 0) (hkq : kq ≤ 0)
    (hmp1 : 1 ≤ p * (2 : ℝ) ^ (-kp)) (hmq1 : 1 ≤ (1 - p) * (2 : ℝ) ^ (-kq))
    (hnum :
      let xp := (p * (2 : ℝ) ^ (-kp) - 1) / (p * (2 : ℝ) ^ (-kp) + 1)
      let xq := ((1 - p) * (2 : ℝ) ^ (-kq) - 1) / ((1 - p) * (2 : ℝ) ^ (-kq) + 1)
      let up := (kp : ℝ) * (3465735902799 / 5000000000000 : ℝ) +
        2 * ((∑ i ∈ Finset.range n, xp ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
          xp ^ (2 * n + 1) / (1 - xp ^ 2))
      let uq := (kq : ℝ) * (3465735902799 / 5000000000000 : ℝ) +
        2 * ((∑ i ∈ Finset.range n, xq ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
          xq ^ (2 * n + 1) / (1 - xq ^ 2));
      r * (11090354889 / 16000000000 : ℝ) ≤ -(p * up + (1 - p) * uq)) :
    r ≤ binEntropy₂ p := by
  have hup := (log_scaled_bounds kp n hkp hmp1).2
  have huq := (log_scaled_bounds kq n hkq hmq1).2
  have hl2_hi := log_two_enclosure_13.2
  rw [binEntropy₂_def, le_div_iff₀ (Real.log_pos one_lt_two), binEntropy_eq_neg_sum]
  dsimp only at hnum hup huq
  nlinarith

private lemma binEntropy₂_le_of_scales (p r : ℝ) (kp kq : ℤ) (n : ℕ)
    (hp0 : 0 < p) (hp1 : p < 1) (hkp : kp ≤ 0) (hkq : kq ≤ 0)
    (hmp1 : 1 ≤ p * (2 : ℝ) ^ (-kp)) (hmq1 : 1 ≤ (1 - p) * (2 : ℝ) ^ (-kq))
    (hnum :
      let xp := (p * (2 : ℝ) ^ (-kp) - 1) / (p * (2 : ℝ) ^ (-kp) + 1)
      let xq := ((1 - p) * (2 : ℝ) ^ (-kq) - 1) / ((1 - p) * (2 : ℝ) ^ (-kq) + 1)
      let lp := (kp : ℝ) * (11090354889 / 16000000000 : ℝ) +
        2 * (∑ i ∈ Finset.range n, xp ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
      let lq := (kq : ℝ) * (11090354889 / 16000000000 : ℝ) +
        2 * (∑ i ∈ Finset.range n, xq ^ (2 * i + 1) / (2 * (i : ℝ) + 1));
      -(p * lp + (1 - p) * lq) ≤ r * (3465735902799 / 5000000000000 : ℝ)) :
    binEntropy₂ p ≤ r := by
  have hlp := (log_scaled_bounds kp n hkp hmp1).1
  have hlq := (log_scaled_bounds kq n hkq hmq1).1
  have hl2_lo := log_two_enclosure_13.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbin_nn : 0 ≤ Real.binEntropy p := Real.binEntropy_nonneg hp0.le hp1.le
  have hbin := binEntropy_eq_neg_sum p
  dsimp only at hnum hlp hlq
  have hr_nn : 0 ≤ r := by nlinarith
  rw [binEntropy₂_def, div_le_iff₀ hlog2_pos, hbin]
  nlinarith

end NumericalEntropyHelpers

section CambieRoots

/-- Cambie's root function `h(x)(2 - h(x)) - h(2x - x²)` characterizing two-point distributions
at which the independent and dependent entropy terms simultaneously match `E[h(p)]`. -/
noncomputable def cambieRootFn (x : ℝ) : ℝ :=
  binEntropy₂ x * (2 - binEntropy₂ x) - binEntropy₂ (2 * x - x ^ 2)

/-- Definitional unfolding of `cambieRootFn`. -/
theorem cambieRootFn_def (x : ℝ) :
    cambieRootFn x = binEntropy₂ x * (2 - binEntropy₂ x) - binEntropy₂ (2 * x - x ^ 2) := by
  unfold cambieRootFn; rfl

@[fun_prop] theorem cambieRootFn_continuous : Continuous cambieRootFn := by
  rw [show cambieRootFn = fun x ↦ binEntropy₂ x * (2 - binEntropy₂ x) - binEntropy₂ (2 * x - x ^ 2)
    from funext cambieRootFn_def]
  fun_prop

/-- `cambieRootFn` is strictly increasing on `[3 / 10, 1 / 2]`, since `h(x)(2 - h(x))` strictly
increases on `[0, 1 / 2]` while `2x - x² ∈ [1 / 2, 1]` makes `-h(2x - x²)` strictly increase. -/
theorem cambieRootFn_strictMonoOn : StrictMonoOn cambieRootFn (Set.Icc (3 / 10 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hx_half : x ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_half : y ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hh_lt : binEntropy₂ x < binEntropy₂ y := binEntropy₂_strictMonoOn hx_half hy_half hxy
  have hhx_le : binEntropy₂ x ≤ 1 := binEntropy₂_le_one x
  have hhy_le : binEntropy₂ y ≤ 1 := binEntropy₂_le_one y
  have hquad_lt : binEntropy₂ x * (2 - binEntropy₂ x) < binEntropy₂ y * (2 - binEntropy₂ y) := by
    nlinarith
  have hqx : 2 * x - x ^ 2 ∈ Set.Icc (2⁻¹ : ℝ) 1 :=
    ⟨by nlinarith [hx.1, hx.2], by nlinarith [sq_nonneg (1 - x)]⟩
  have hqy : 2 * y - y ^ 2 ∈ Set.Icc (2⁻¹ : ℝ) 1 :=
    ⟨by nlinarith [hy.1, hy.2], by nlinarith [sq_nonneg (1 - y)]⟩
  have hanti : binEntropy₂ (2 * y - y ^ 2) < binEntropy₂ (2 * x - x ^ 2) :=
    binEntropy₂_strictAntiOn hqx hqy (by nlinarith [hx.2, hy.2])
  rw [cambieRootFn_def, cambieRootFn_def]
  linarith

private lemma cambieRootFn_pos_1394 : 0 < cambieRootFn (1394 / 10000 : ℝ) := by
  have h1 := binEntropy₂_ge_of_scales (1394 / 10000) (5826651 / 10000000) (-3) (-1) 7
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h1_le : binEntropy₂ (1394 / 10000 : ℝ) ≤ 1 := binEntropy₂_le_one _
  have h2 := binEntropy₂_le_of_scales (2 * (1394 / 10000) - (1394 / 10000) ^ 2)
    (825791 / 1000000) (-2) (-1) 7 (by norm_num) (by norm_num) (by omega) (by omega)
    (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  rw [cambieRootFn_def]
  nlinarith

private lemma cambieRootFn_neg_1396 : cambieRootFn (1396 / 10000 : ℝ) < 0 := by
  have h1 := binEntropy₂_le_of_scales (1396 / 10000) (2915953 / 5000000) (-3) (-1) 7
    (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h1_nn : 0 ≤ binEntropy₂ (1396 / 10000 : ℝ) := binEntropy₂_nonneg (by norm_num) (by norm_num)
  have h2 := binEntropy₂_ge_of_scales (2 * (1396 / 10000) - (1396 / 10000) ^ 2)
    (826311 / 1000000) (-2) (-1) 7 (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  rw [cambieRootFn_def]
  nlinarith

/-- Existence of the smaller root `b₁ ∈ (0.1394, 0.1396)` of `cambieRootFn`. -/
theorem exists_root_b₁ :
    ∃ b₁ ∈ Set.Ioo (1394 / 10000 : ℝ) (1396 / 10000), cambieRootFn b₁ = 0 := by
  have hpos := cambieRootFn_pos_1394
  have hneg := cambieRootFn_neg_1396
  obtain ⟨b₁, hb₁, hroot⟩ := intermediate_value_Icc' (by norm_num)
    cambieRootFn_continuous.continuousOn ⟨hneg.le, hpos.le⟩
  refine ⟨b₁, ⟨lt_of_le_of_ne hb₁.1 ?_, lt_of_le_of_ne hb₁.2 ?_⟩, hroot⟩
  · intro heq; subst heq; linarith
  · intro heq; subst heq; linarith

private lemma cambieRootFn_neg_dyadic_lo :
    cambieRootFn (176874665 / 536870912 : ℝ) < 0 := by
  have h1 := binEntropy₂_le_of_scales (176874665 / 536870912) (457184154911 / 500000000000)
    (-2) (-1) 11 (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h1_nn : 0 ≤ binEntropy₂ (176874665 / 536870912 : ℝ) :=
    binEntropy₂_nonneg (by norm_num) (by norm_num)
  have h2 := binEntropy₂_ge_of_scales (2 * (176874665 / 536870912) - (176874665 / 536870912) ^ 2)
    (124083401821 / 125000000000) (-1) (-2) 11 (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  rw [cambieRootFn_def]
  nlinarith

private lemma binEntropy₂_dyadic_hi_upper :
    binEntropy₂ (88437333 / 268435456 : ℝ) ≤ (4571841559 / 5000000000 : ℝ) :=
  binEntropy₂_le_of_scales (88437333 / 268435456) (4571841559 / 5000000000) (-2) (-1) 11
    (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

private lemma cambieRootFn_pos_dyadic_hi :
    0 < cambieRootFn (88437333 / 268435456 : ℝ) := by
  have h1 := binEntropy₂_ge_of_scales (88437333 / 268435456) (914368311653 / 1000000000000)
    (-2) (-1) 11 (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h1_le : binEntropy₂ (88437333 / 268435456 : ℝ) ≤ 1 := binEntropy₂_le_one _
  have h2 := binEntropy₂_le_of_scales (2 * (88437333 / 268435456) - (88437333 / 268435456) ^ 2)
    (39706688557 / 40000000000) (-1) (-2) 11 (by norm_num) (by norm_num) (by omega) (by omega)
    (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  rw [cambieRootFn_def]
  nlinarith

/-- Existence of the larger root `b₂ ∈ (0.3294547, 0.3294548)` of `cambieRootFn`. -/
theorem exists_root_b₂ :
    ∃ b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000), cambieRootFn b₂ = 0 := by
  obtain ⟨b₂, hb₂, hroot⟩ := intermediate_value_Icc (by norm_num)
    cambieRootFn_continuous.continuousOn
    ⟨cambieRootFn_neg_dyadic_lo.le, cambieRootFn_pos_dyadic_hi.le⟩
  exact ⟨b₂, ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩, hroot⟩

/-- Atomic weight `a(b) = (1 - h(b)) / (2 - h(b))` at mass `1` balancing the dependent entropy
term `(1 - 2a)` against `(1 - a) h(b)` for `b ∈ [1 / 4, 1 / 2]`. -/
noncomputable def aOfRoot (b : ℝ) : ℝ := (1 - binEntropy₂ b) / (2 - binEntropy₂ b)

/-- Definitional unfolding of `aOfRoot`. -/
theorem aOfRoot_def (b : ℝ) : aOfRoot b = (1 - binEntropy₂ b) / (2 - binEntropy₂ b) := by
  unfold aOfRoot; rfl

/-- Expectation `c(b) = a(b) + (1 - a(b)) b` of the two-point distribution on `{b, 1}` with mass
`aOfRoot b` at `1`. -/
noncomputable def cOfRoot (b : ℝ) : ℝ := aOfRoot b + (1 - aOfRoot b) * b

/-- Definitional unfolding of `cOfRoot`. -/
theorem cOfRoot_def (b : ℝ) : cOfRoot b = aOfRoot b + (1 - aOfRoot b) * b := by
  unfold cOfRoot; rfl

private lemma two_sub_binEntropy₂_pos (b : ℝ) : 0 < 2 - binEntropy₂ b := by
  linarith [binEntropy₂_le_one b]

lemma one_sub_aOfRoot (b : ℝ) : 1 - aOfRoot b = 1 / (2 - binEntropy₂ b) := by
  have hne : 2 - binEntropy₂ b ≠ 0 := (two_sub_binEntropy₂_pos b).ne'
  rw [aOfRoot_def]; field_simp [hne]; ring

lemma one_sub_two_mul_aOfRoot (b : ℝ) :
    1 - 2 * aOfRoot b = (1 - aOfRoot b) * binEntropy₂ b := by
  have hne : 2 - binEntropy₂ b ≠ 0 := (two_sub_binEntropy₂_pos b).ne'
  rw [aOfRoot_def]; field_simp [hne]; ring

lemma aOfRoot_mem_Ioo {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1 / 2) :
    aOfRoot b ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hh_pos : 0 < binEntropy₂ b := binEntropy₂_pos hb₀ (by linarith)
  have hh_lt : binEntropy₂ b < 1 := binEntropy₂_lt_one.2 (by linarith)
  have hden : 0 < 2 - binEntropy₂ b := two_sub_binEntropy₂_pos b
  rw [aOfRoot_def]
  exact ⟨div_pos (by linarith) hden, (div_lt_iff₀ hden).2 (by linarith)⟩

private lemma root_b₂_mem_dyadic_Ioo {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    b₂ ∈ Set.Ioo (176874665 / 536870912 : ℝ) (88437333 / 268435456) := by
  have hb₂_Icc : b₂ ∈ Set.Icc (3 / 10 : ℝ) (1 / 2) := ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩
  have hlo_Icc : (176874665 / 536870912 : ℝ) ∈ Set.Icc (3 / 10 : ℝ) (1 / 2) := by norm_num
  have hhi_Icc : (88437333 / 268435456 : ℝ) ∈ Set.Icc (3 / 10 : ℝ) (1 / 2) := by norm_num
  refine ⟨?_, ?_⟩
  · by_contra! hle
    linarith [cambieRootFn_strictMonoOn.monotoneOn hb₂_Icc hlo_Icc hle, cambieRootFn_neg_dyadic_lo]
  · by_contra! hge
    linarith [cambieRootFn_strictMonoOn.monotoneOn hhi_Icc hb₂_Icc hge, cambieRootFn_pos_dyadic_hi]

private lemma binEntropy₂_dyadic_lo_lower :
    (9143683097 / 10000000000 : ℝ) ≤ binEntropy₂ (176874665 / 536870912 : ℝ) :=
  binEntropy₂_ge_of_scales (176874665 / 536870912) (9143683097 / 10000000000) (-2) (-1) 11
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- Any root `b₂ ∈ (0.3294547, 0.3294548)` of `cambieRootFn` yields an expectation threshold
`cOfRoot b₂ > 0.38234553`. -/
theorem cOfRoot_gt_38234553 {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    (38234553 / 100000000 : ℝ) < cOfRoot b₂ := by
  have hb₂_dy := root_b₂_mem_dyadic_Ioo hb₂ hroot
  have hh_b₂ : binEntropy₂ b₂ ≤ (4571841559 / 5000000000 : ℝ) :=
    (binEntropy₂_monoOn ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩ ⟨by norm_num, by norm_num⟩
      hb₂_dy.2.le).trans binEntropy₂_dyadic_hi_upper
  have hden : 0 < 2 - binEntropy₂ b₂ := two_sub_binEntropy₂_pos b₂
  have ha_lo : ((1 : ℝ) - 4571841559 / 5000000000) / (2 - 4571841559 / 5000000000) ≤
      aOfRoot b₂ := by
    rw [aOfRoot_def, le_div_iff₀ hden]; nlinarith
  have ha_lt_one : aOfRoot b₂ < 1 := by
    linarith [(aOfRoot_mem_Ioo (b := b₂) (by linarith [hb₂.1]) (by linarith [hb₂.2])).2]
  rw [cOfRoot_def]
  nlinarith [hb₂_dy.1]

/-- Any root `b₂ ∈ (0.3294547, 0.3294548)` of `cambieRootFn` yields an expectation threshold
`cOfRoot b₂ < 0.38234554`. -/
theorem cOfRoot_lt_38234554 {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    cOfRoot b₂ < (38234554 / 100000000 : ℝ) := by
  have hb₂_dy := root_b₂_mem_dyadic_Ioo hb₂ hroot
  have hh_b₂ : (9143683097 / 10000000000 : ℝ) ≤ binEntropy₂ b₂ :=
    binEntropy₂_dyadic_lo_lower.trans (binEntropy₂_monoOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩ hb₂_dy.1.le)
  have hden : 0 < 2 - binEntropy₂ b₂ := two_sub_binEntropy₂_pos b₂
  have ha_hi : aOfRoot b₂ ≤
      ((1 : ℝ) - 9143683097 / 10000000000) / (2 - 9143683097 / 10000000000) := by
    rw [aOfRoot_def, div_le_iff₀ hden]; nlinarith
  have hc_alt : cOfRoot b₂ = aOfRoot b₂ * (1 - b₂) + b₂ := by rw [cOfRoot_def]; ring
  have h1b_pos : 0 < 1 - b₂ := by linarith [hb₂.2]
  rw [hc_alt]
  nlinarith [hb₂_dy.2]

/-- Any root `b₂ ∈ (0.3294547, 0.3294548)` of `cambieRootFn` strictly exceeds `c₀ = 0.3823455`. -/
theorem cOfRoot_gt_c₀ {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    (c₀ : ℝ) < cOfRoot b₂ := by
  have hc₀_val : c₀ = 3823455 / 10000000 := rfl
  have hc₀ : (c₀ : ℝ) < 38234553 / 100000000 := by rw [hc₀_val]; norm_num
  exact hc₀.trans (cOfRoot_gt_38234553 hb₂ hroot)

/-- Optimal mixture parameter `α(b) = g₁'(b) / (g₁'(b) - g₂'(b))` matching the two-point boundary
slopes around `x = b` (`sec:betterconstant`, `main.tex:278`). -/
noncomputable def alphaOpt (b : ℝ) : ℝ :=
  let c := cOfRoot b
  let u := 1 - b
  let A := (1 - c) ^ 2 * (2 * u * ((Real.log (2 * b - b ^ 2) - Real.log (u ^ 2)) / Real.log 2))
  let B := 2 * (b - c)
  let D := (1 - c) * (binEntropy₂ u + u * ((Real.log b - Real.log u) / Real.log 2))
  (A - D) / (A - B)

/-- Definitional unfolding of `alphaOpt`. -/
theorem alphaOpt_def (b : ℝ) :
    alphaOpt b =
      let c := cOfRoot b
      let u := 1 - b
      let A := (1 - c) ^ 2 * (2 * u * ((Real.log (2 * b - b ^ 2) - Real.log (u ^ 2)) / Real.log 2))
      let B := 2 * (b - c)
      let D := (1 - c) * (binEntropy₂ u + u * ((Real.log b - Real.log u) / Real.log 2))
      (A - D) / (A - B) := by
  unfold alphaOpt; rfl

private def alphaOptCheckOpt : Option Bool := do
  let bLo := qf 176874665 536870912; let bHi := qf 88437333 268435456
  let cLo := qf 38234553 100000000; let cHi := qf 38234554 100000000
  let hLo := qf 9143683097 10000000000; let hHi := qf 4571841559 5000000000
  let uLo := qSub qOne bHi; let uHi := qSub qOne bLo
  let (l2b_lo, _) ← qLogBounds (qSub (qMul qTwo bLo) (qPow bLo 2)) 11
  let (_, l2b_hi) ← qLogBounds (qSub (qMul qTwo bHi) (qPow bHi 2)) 11
  let (l1b_lo, _) ← qLogBounds (qSub qOne bHi) 11
  let (_, l1b_hi) ← qLogBounds (qSub qOne bLo) 11
  let (lb_lo, _) ← qLogBounds bLo 11
  let (_, lb_hi) ← qLogBounds bHi 11
  let ldLo := qDiv (qSub l2b_lo (qMul qTwo l1b_hi)) qLog2Hi
  let ldHi := qDiv (qSub l2b_hi (qMul qTwo l1b_lo)) qLog2Lo
  let aLo := qMul (qPow (qSub qOne cHi) 2) (qMul (qMul qTwo uLo) ldLo)
  let aHi := qMul (qPow (qSub qOne cLo) 2) (qMul (qMul qTwo uHi) ldHi)
  let bLoVal := qMul qTwo (qSub bLo cHi); let bHiVal := qMul qTwo (qSub bHi cLo)
  let lbLo := qDiv (qSub lb_lo l1b_hi) qLog2Lo
  let lbHi := qDiv (qSub lb_hi l1b_lo) qLog2Hi
  let dInLo := qAdd hLo (qMul uHi lbLo); let dInHi := qAdd hHi (qMul uLo lbHi)
  let dLo := qMul (qSub qOne cHi) dInLo; let dHi := qMul (qSub qOne cLo) dInHi
  some (qLe qZero ldLo && qLe lb_hi l1b_lo && qLe qZero dInLo && qLt qZero (qSub aLo bHiVal) &&
    qLe (qf 356068 10000000) (qDiv (qSub aLo dHi) (qSub aHi bLoVal)) &&
    qLe (qDiv (qSub aHi dLo) (qSub aLo bHiVal)) (qf 356072 10000000))

private def alphaOptCheck : Bool := alphaOptCheckOpt.getD false

private lemma alphaOptCheck_ok : alphaOptCheck = true := by decide

/-- Certified enclosure `alphaOpt b₂ ∈ [0.0356068, 0.0356072]` for any root `b₂` of
`cambieRootFn` in `(0.3294547, 0.3294548)`. -/
theorem alphaOpt_mem_Icc {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    alphaOpt b₂ ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000) := by
  have hb₂_dy := root_b₂_mem_dyadic_Ioo hb₂ hroot
  have hc_lo : (38234553 / 100000000 : ℝ) ≤ cOfRoot b₂ := (cOfRoot_gt_38234553 hb₂ hroot).le
  have hc_hi : cOfRoot b₂ ≤ (38234554 / 100000000 : ℝ) := (cOfRoot_lt_38234554 hb₂ hroot).le
  have hh_lo : (9143683097 / 10000000000 : ℝ) ≤ binEntropy₂ b₂ :=
    binEntropy₂_dyadic_lo_lower.trans (binEntropy₂_monoOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩ hb₂_dy.1.le)
  have hh_hi : binEntropy₂ b₂ ≤ (4571841559 / 5000000000 : ℝ) :=
    (binEntropy₂_monoOn ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩ ⟨by norm_num, by norm_num⟩
      hb₂_dy.2.le).trans binEntropy₂_dyadic_hi_upper
  have hdec := alphaOptCheck_ok
  unfold alphaOptCheck at hdec
  cases hopt : alphaOptCheckOpt with
  | none => rw [hopt] at hdec; simp at hdec
  | some ok =>
    rw [hopt] at hdec; obtain rfl : ok = true := by simpa using hdec
    unfold alphaOptCheckOpt at hopt
    dsimp only [Bind.bind] at hopt
    obtain ⟨⟨l2b_lo, _⟩, e1, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨⟨_, l2b_hi⟩, e2, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨⟨l1b_lo, _⟩, e3, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨⟨_, l1b_hi⟩, e4, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨⟨lb_lo, _⟩, e5, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨⟨_, lb_hi⟩, e6, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    have hchk := Option.some.inj hopt
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hld_nn, hlb_le⟩, hdin_nn⟩, had_pos⟩, ha_lb⟩, ha_ub⟩
    obtain ⟨_, h2bLo_pos, hl2b_lo, _⟩ := qLogBounds_sound e1
    obtain ⟨_, _, _, hl2b_hi⟩ := qLogBounds_sound e2
    obtain ⟨_, h1bHi_pos, hl1b_lo, _⟩ := qLogBounds_sound e3
    obtain ⟨_, _, _, hl1b_hi⟩ := qLogBounds_sound e4
    obtain ⟨_, hbLo_pos, hlb_lo, _⟩ := qLogBounds_sound e5
    obtain ⟨_, _, _, hlb_hi⟩ := qLogBounds_sound e6
    have hbLo_r : (qf 176874665 536870912).toReal = 176874665 / 536870912 := by
      norm_num [qf_toReal]
    have hbHi_r : (qf 88437333 268435456).toReal = 88437333 / 268435456 := by norm_num [qf_toReal]
    have hcLo_r : (qf 38234553 100000000).toReal = 38234553 / 100000000 := by norm_num [qf_toReal]
    have hcHi_r : (qf 38234554 100000000).toReal = 38234554 / 100000000 := by norm_num [qf_toReal]
    have hhLo_r : (qf 9143683097 10000000000).toReal = 9143683097 / 10000000000 := by
      norm_num [qf_toReal]
    have hhHi_r : (qf 4571841559 5000000000).toReal = 4571841559 / 5000000000 := by
      norm_num [qf_toReal]
    have h1b₂_pos : 0 < 1 - b₂ := by linarith [hb₂.2]
    have h2b_mono_lo : 2 * (176874665 / 536870912 : ℝ) - (176874665 / 536870912) ^ 2 ≤
        2 * b₂ - b₂ ^ 2 := by nlinarith [hb₂.2, hb₂_dy.1]
    have h2b_mono_hi : 2 * b₂ - b₂ ^ 2 ≤
        2 * (88437333 / 268435456 : ℝ) - (88437333 / 268435456) ^ 2 := by
      nlinarith [hb₂.2, hb₂_dy.2]
    rw [qSub_toReal, qMul_toReal, qPow_toReal, qTwo_real, hbLo_r] at h2bLo_pos hl2b_lo
    rw [qSub_toReal, qMul_toReal, qPow_toReal, qTwo_real, hbHi_r] at hl2b_hi
    rw [qSub_toReal, qOne_real, hbHi_r] at h1bHi_pos hl1b_lo
    rw [qSub_toReal, qOne_real, hbLo_r] at hl1b_hi
    rw [hbLo_r] at hbLo_pos hlb_lo
    rw [hbHi_r] at hlb_hi
    have hlog2b_lo : l2b_lo.toReal ≤ Real.log (2 * b₂ - b₂ ^ 2) :=
      hl2b_lo.trans (Real.log_le_log h2bLo_pos h2b_mono_lo)
    have hlog2b_hi : Real.log (2 * b₂ - b₂ ^ 2) ≤ l2b_hi.toReal :=
      (Real.log_le_log (by linarith [h2bLo_pos, h2b_mono_lo]) h2b_mono_hi).trans hl2b_hi
    have hlog1b_lo : l1b_lo.toReal ≤ Real.log (1 - b₂) :=
      hl1b_lo.trans (Real.log_le_log h1bHi_pos (by linarith [hb₂_dy.2]))
    have hlog1b_hi : Real.log (1 - b₂) ≤ l1b_hi.toReal :=
      (Real.log_le_log h1b₂_pos (by linarith [hb₂_dy.1])).trans hl1b_hi
    have hlogb_lo : lb_lo.toReal ≤ Real.log b₂ :=
      hlb_lo.trans (Real.log_le_log hbLo_pos hb₂_dy.1.le)
    have hlogb_hi : Real.log b₂ ≤ lb_hi.toReal :=
      (Real.log_le_log (hbLo_pos.trans hb₂_dy.1) hb₂_dy.2.le).trans hlb_hi
    have hl2 := log_two_bounds
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hqlog2Lo_pos : 0 < qLog2Lo.toReal := by
      simpa only [qZero_real] using qLt_sound (by decide : qLt qZero qLog2Lo = true)
    have hqlog2Hi_pos : 0 < qLog2Hi.toReal := by
      simpa only [qZero_real] using qLt_sound (by decide : qLt qZero qLog2Hi = true)
    set ldLoR := (l2b_lo.toReal - 2 * l1b_hi.toReal) / qLog2Hi.toReal
    set ldHiR := (l2b_hi.toReal - 2 * l1b_lo.toReal) / qLog2Lo.toReal
    set lbLoR := (lb_lo.toReal - l1b_hi.toReal) / qLog2Lo.toReal
    set lbHiR := (lb_hi.toReal - l1b_lo.toReal) / qLog2Hi.toReal
    set uLoR := 1 - (88437333 / 268435456 : ℝ)
    set uHiR := 1 - (176874665 / 536870912 : ℝ)
    set c1LoR := (1 - (38234554 / 100000000 : ℝ)) ^ 2
    set c1HiR := (1 - (38234553 / 100000000 : ℝ)) ^ 2
    set aLoR := c1LoR * (2 * uLoR * ldLoR)
    set aHiR := c1HiR * (2 * uHiR * ldHiR)
    set bLoR := 2 * ((176874665 / 536870912 : ℝ) - 38234554 / 100000000)
    set bHiR := 2 * ((88437333 / 268435456 : ℝ) - 38234553 / 100000000)
    set dInLoR := (9143683097 / 10000000000 : ℝ) + uHiR * lbLoR
    set dInHiR := (4571841559 / 5000000000 : ℝ) + uLoR * lbHiR
    set dLoR := (1 - (38234554 / 100000000 : ℝ)) * dInLoR
    set dHiR := (1 - (38234553 / 100000000 : ℝ)) * dInHiR
    have hldLo_nn : 0 ≤ ldLoR := by
      have hr := qLe_sound hld_nn
      rwa [qZero_real, qDiv_toReal_of_pos hqlog2Hi_pos, qSub_toReal, qMul_toReal, qTwo_real] at hr
    have hlb_neg : lb_hi.toReal ≤ l1b_lo.toReal := qLe_sound hlb_le
    have hdInLo_nn : 0 ≤ dInLoR := by
      have hr := qLe_sound hdin_nn
      rw [qZero_real, qAdd_toReal, qMul_toReal, qSub_toReal, qOne_real, hhLo_r, hbLo_r] at hr
      simpa only [qDiv_toReal_of_pos hqlog2Lo_pos, qSub_toReal] using hr
    have haLo_bHi_pos : 0 < aLoR - bHiR := by
      have hr := qLt_sound had_pos
      rw [qZero_real, qSub_toReal, qMul_toReal, qPow_toReal, qMul_toReal, qMul_toReal,
        qMul_toReal, qSub_toReal, qSub_toReal, qSub_toReal, qOne_real, qTwo_real,
        hcLo_r, hcHi_r, hbHi_r] at hr
      simpa only [qDiv_toReal_of_pos hqlog2Hi_pos, qSub_toReal, qMul_toReal, qTwo_real] using hr
    have hld_exact_pos : 0 ≤ l2b_lo.toReal - 2 * l1b_hi.toReal := by
      dsimp [ldLoR] at hldLo_nn
      rw [le_div_iff₀ hqlog2Hi_pos] at hldLo_nn
      linarith only [hldLo_nn]
    have hld_lo : ldLoR ≤ (Real.log (2 * b₂ - b₂ ^ 2) - Real.log ((1 - b₂) ^ 2)) /
        Real.log 2 := by
      rw [Real.log_pow (1 - b₂) 2, Nat.cast_ofNat]
      dsimp [ldLoR]
      calc (l2b_lo.toReal - 2 * l1b_hi.toReal) / qLog2Hi.toReal
          ≤ (l2b_lo.toReal - 2 * l1b_hi.toReal) / Real.log 2 :=
            div_le_div_of_nonneg_left hld_exact_pos hl2_pos hl2.2
        _ ≤ (Real.log (2 * b₂ - b₂ ^ 2) - 2 * Real.log (1 - b₂)) / Real.log 2 :=
            div_le_div_of_nonneg_right (by linarith only [hlog2b_lo, hlog1b_hi]) hl2_pos.le
    have hld_hi : (Real.log (2 * b₂ - b₂ ^ 2) - Real.log ((1 - b₂) ^ 2)) / Real.log 2 ≤
        ldHiR := by
      rw [Real.log_pow (1 - b₂) 2, Nat.cast_ofNat]
      have hnum_hi : 0 ≤ Real.log (2 * b₂ - b₂ ^ 2) - 2 * Real.log (1 - b₂) := by
        linarith only [hld_exact_pos, hlog2b_lo, hlog1b_hi]
      dsimp [ldHiR]
      calc (Real.log (2 * b₂ - b₂ ^ 2) - 2 * Real.log (1 - b₂)) / Real.log 2
          ≤ (Real.log (2 * b₂ - b₂ ^ 2) - 2 * Real.log (1 - b₂)) / qLog2Lo.toReal :=
            div_le_div_of_nonneg_left hnum_hi hqlog2Lo_pos hl2.1
        _ ≤ (l2b_hi.toReal - 2 * l1b_lo.toReal) / qLog2Lo.toReal :=
            div_le_div_of_nonneg_right (by linarith only [hlog2b_hi, hlog1b_lo]) hqlog2Lo_pos.le
    have hlb_lo' : lbLoR ≤ (Real.log b₂ - Real.log (1 - b₂)) / Real.log 2 := by
      dsimp [lbLoR]
      have hnum_neg : Real.log b₂ - Real.log (1 - b₂) ≤ 0 := by
        linarith only [hlogb_hi, hlog1b_lo, hlb_neg]
      calc (lb_lo.toReal - l1b_hi.toReal) / qLog2Lo.toReal
          ≤ (Real.log b₂ - Real.log (1 - b₂)) / qLog2Lo.toReal :=
            div_le_div_of_nonneg_right (by linarith only [hlogb_lo, hlog1b_hi]) hqlog2Lo_pos.le
        _ ≤ (Real.log b₂ - Real.log (1 - b₂)) / Real.log 2 := by
            rw [div_le_div_iff₀ hqlog2Lo_pos hl2_pos]
            nlinarith only [hl2.1, hnum_neg]
    have hlb_hi' : (Real.log b₂ - Real.log (1 - b₂)) / Real.log 2 ≤ lbHiR := by
      dsimp [lbHiR]
      have hnum_neg : lb_hi.toReal - l1b_lo.toReal ≤ 0 := by linarith only [hlb_neg]
      calc (Real.log b₂ - Real.log (1 - b₂)) / Real.log 2
          ≤ (lb_hi.toReal - l1b_lo.toReal) / Real.log 2 :=
            div_le_div_of_nonneg_right (by linarith only [hlogb_hi, hlog1b_lo]) hl2_pos.le
        _ ≤ (lb_hi.toReal - l1b_lo.toReal) / qLog2Hi.toReal := by
            rw [div_le_div_iff₀ hl2_pos hqlog2Hi_pos]
            nlinarith only [hl2.2, hnum_neg]
    set u := 1 - b₂; set c := cOfRoot b₂
    set A := (1 - c) ^ 2 *
      (2 * u * ((Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2))
    set B := 2 * (b₂ - c)
    set D := (1 - c) * (binEntropy₂ u + u * ((Real.log b₂ - Real.log u) / Real.log 2))
    have hu_lo : uLoR ≤ u := by dsimp [uLoR, u]; linarith only [hb₂_dy.2]
    have hu_hi : u ≤ uHiR := by dsimp [uHiR, u]; linarith only [hb₂_dy.1]
    have huLo_nn : 0 ≤ uLoR := by dsimp [uLoR]; norm_num
    have h1c_lo : 1 - (38234554 / 100000000 : ℝ) ≤ 1 - c := by dsimp [c]; linarith only [hc_hi]
    have h1c_hi : 1 - c ≤ 1 - (38234553 / 100000000 : ℝ) := by dsimp [c]; linarith only [hc_lo]
    have h1cLo_nn : 0 ≤ 1 - (38234554 / 100000000 : ℝ) := by norm_num
    have h1csq_lo : c1LoR ≤ (1 - c) ^ 2 := by
      dsimp [c1LoR]; nlinarith only [h1c_lo, h1cLo_nn]
    have h1csq_hi : (1 - c) ^ 2 ≤ c1HiR := by
      dsimp [c1HiR]; nlinarith only [h1c_hi, h1c_lo, h1cLo_nn]
    have haLo_le : aLoR ≤ A := by
      have hm1 : uLoR * ldLoR ≤ u * ldLoR := mul_le_mul_of_nonneg_right hu_lo hldLo_nn
      have hm2 : u * ldLoR ≤
          u * ((Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hld_lo h1b₂_pos.le
      have hm3 : 2 * uLoR * ldLoR ≤
          2 * u * ((Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (hm1.trans hm2) (by norm_num : (0 : ℝ) ≤ 2)
      have hm4 : c1LoR * (2 * uLoR * ldLoR) ≤
          (1 - c) ^ 2 *
            (2 * u * ((Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2)) :=
        mul_le_mul h1csq_lo hm3 (mul_nonneg (mul_nonneg (by norm_num) huLo_nn) hldLo_nn)
          (sq_nonneg _)
      simpa only [aLoR, A, mul_assoc] using hm4
    have haHi_ge : A ≤ aHiR := by
      have hld_nn : 0 ≤ (Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2 :=
        hldLo_nn.trans hld_lo
      have hm1 : u * ((Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2) ≤
          uHiR * ldHiR :=
        mul_le_mul hu_hi hld_hi hld_nn (huLo_nn.trans (hu_lo.trans hu_hi))
      have hm2 : (1 - c) ^ 2 *
            (2 * u * ((Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2)) ≤
          c1HiR * (2 * uHiR * ldHiR) :=
        mul_le_mul h1csq_hi (by linarith only [hm1]) (by positivity) (by dsimp [c1HiR]; positivity)
      simpa only [aHiR, A, mul_assoc] using hm2
    have hbLo_le : bLoR ≤ B := by dsimp [bLoR, B, c]; linarith only [hb₂_dy.1, hc_hi]
    have hbHi_ge : B ≤ bHiR := by dsimp [bHiR, B, c]; linarith only [hb₂_dy.2, hc_lo]
    have hlb_neg' : (Real.log b₂ - Real.log u) / Real.log 2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hl2_pos.le
      have hbu_le : b₂ ≤ u := by dsimp only [u]; linarith only [hb₂.2]
      linarith only [Real.log_le_log (hbLo_pos.trans hb₂_dy.1) hbu_le]
    have hdIn_lo :
        dInLoR ≤ binEntropy₂ u + u * ((Real.log b₂ - Real.log u) / Real.log 2) := by
      have hbu : binEntropy₂ u = binEntropy₂ b₂ := by dsimp [u]; exact binEntropy₂_one_sub b₂
      have hm1 : uHiR * lbLoR ≤ u * ((Real.log b₂ - Real.log u) / Real.log 2) := by
        calc uHiR * lbLoR ≤ uHiR * ((Real.log b₂ - Real.log u) / Real.log 2) :=
              mul_le_mul_of_nonneg_left hlb_lo' (huLo_nn.trans (hu_lo.trans hu_hi))
          _ ≤ u * ((Real.log b₂ - Real.log u) / Real.log 2) :=
              mul_le_mul_of_nonpos_right hu_hi hlb_neg'
      dsimp [dInLoR]; rw [hbu]; linarith only [hh_lo, hm1]
    have hdIn_hi :
        binEntropy₂ u + u * ((Real.log b₂ - Real.log u) / Real.log 2) ≤ dInHiR := by
      have hbu : binEntropy₂ u = binEntropy₂ b₂ := by dsimp [u]; exact binEntropy₂_one_sub b₂
      have hm1 : u * ((Real.log b₂ - Real.log u) / Real.log 2) ≤ uLoR * lbHiR := by
        calc u * ((Real.log b₂ - Real.log u) / Real.log 2)
            ≤ uLoR * ((Real.log b₂ - Real.log u) / Real.log 2) :=
              mul_le_mul_of_nonpos_right hu_lo hlb_neg'
          _ ≤ uLoR * lbHiR := mul_le_mul_of_nonneg_left hlb_hi' huLo_nn
      dsimp [dInHiR]; rw [hbu]; linarith only [hh_hi, hm1]
    have hdLo_le : dLoR ≤ D :=
      mul_le_mul h1c_lo hdIn_lo hdInLo_nn (h1cLo_nn.trans h1c_lo)
    have hdHi_ge : D ≤ dHiR := by
      have hdin_nn' : 0 ≤ binEntropy₂ u + u * ((Real.log b₂ - Real.log u) / Real.log 2) :=
        hdInLo_nn.trans hdIn_lo
      exact mul_le_mul h1c_hi hdIn_hi hdin_nn' (h1cLo_nn.trans (h1c_lo.trans h1c_hi))
    have haB_pos : 0 < A - B := by linarith only [haLo_le, hbHi_ge, haLo_bHi_pos]
    have haHi_bLo_pos : 0 < aHiR - bLoR := by
      linarith only [haLo_le, haHi_ge, hbLo_le, hbHi_ge, haLo_bHi_pos]
    have hlb_q : (356068 / 10000000 : ℝ) ≤ (aLoR - dHiR) / (aHiR - bLoR) := by
      have hr := qLe_sound ha_lb
      rw [show (qf 356068 10000000).toReal = 356068 / 10000000 by norm_num [qf_toReal]] at hr
      rw [qDiv_toReal_of_pos (by
        rw [qSub_toReal, qMul_toReal, qPow_toReal, qMul_toReal, qMul_toReal, qMul_toReal,
          qSub_toReal, qSub_toReal, qSub_toReal, qOne_real, qTwo_real,
          hcLo_r, hcHi_r, hbLo_r]
        simpa only [qDiv_toReal_of_pos hqlog2Lo_pos, qSub_toReal, qMul_toReal, qTwo_real]
          using haHi_bLo_pos)] at hr
      simp only [qSub_toReal, qAdd_toReal, qMul_toReal, qPow_toReal, qOne_real, qTwo_real,
        hcLo_r, hcHi_r, hhHi_r, hbLo_r, hbHi_r,
        qDiv_toReal_of_pos hqlog2Hi_pos, qDiv_toReal_of_pos hqlog2Lo_pos] at hr
      exact hr
    have hub_q : (aHiR - dLoR) / (aLoR - bHiR) ≤ (356072 / 10000000 : ℝ) := by
      have hr := qLe_sound ha_ub
      rw [show (qf 356072 10000000).toReal = 356072 / 10000000 by norm_num [qf_toReal]] at hr
      rw [qDiv_toReal_of_pos (by
        rw [qSub_toReal, qMul_toReal, qPow_toReal, qMul_toReal, qMul_toReal, qMul_toReal,
          qSub_toReal, qSub_toReal, qSub_toReal, qOne_real, qTwo_real,
          hcLo_r, hcHi_r, hbHi_r]
        simpa only [qDiv_toReal_of_pos hqlog2Hi_pos, qSub_toReal, qMul_toReal, qTwo_real]
          using haLo_bHi_pos)] at hr
      simp only [qSub_toReal, qAdd_toReal, qMul_toReal, qPow_toReal, qOne_real, qTwo_real,
        hcLo_r, hcHi_r, hhLo_r, hbLo_r, hbHi_r,
        qDiv_toReal_of_pos hqlog2Hi_pos, qDiv_toReal_of_pos hqlog2Lo_pos] at hr
      exact hr
    have hlb_num_nn : 0 ≤ aLoR - dHiR := by
      rw [le_div_iff₀ haHi_bLo_pos] at hlb_q
      have hpos : 0 ≤ (356068 / 10000000 : ℝ) * (aHiR - bLoR) :=
        mul_nonneg (by norm_num) haHi_bLo_pos.le
      linarith only [hlb_q, hpos]
    have hlb_final : (356068 / 10000000 : ℝ) ≤ (A - D) / (A - B) := by
      calc (356068 / 10000000 : ℝ) ≤ (aLoR - dHiR) / (aHiR - bLoR) := hlb_q
        _ ≤ (aLoR - dHiR) / (A - B) :=
            div_le_div_of_nonneg_left hlb_num_nn haB_pos
              (by linarith only [haHi_ge, hbLo_le])
        _ ≤ (A - D) / (A - B) :=
            div_le_div_of_nonneg_right (by linarith only [haLo_le, hdHi_ge]) haB_pos.le
    have hub_final : (A - D) / (A - B) ≤ (356072 / 10000000 : ℝ) := by
      have hnum_nn : 0 ≤ A - D := hlb_num_nn.trans (by linarith only [haLo_le, hdHi_ge])
      calc (A - D) / (A - B)
          ≤ (A - D) / (aLoR - bHiR) :=
            div_le_div_of_nonneg_left hnum_nn haLo_bHi_pos
              (by linarith only [haLo_le, hbHi_ge])
        _ ≤ (aHiR - dLoR) / (aLoR - bHiR) :=
            div_le_div_of_nonneg_right (by linarith only [haHi_ge, hdLo_le]) haLo_bHi_pos.le
        _ ≤ 356072 / 10000000 := hub_q
    rw [alphaOpt_def]; exact ⟨hlb_final, hub_final⟩

/-- At any root `b₂ ∈ (0.3294547, 0.3294548)` of `cambieRootFn`, the slope `k'(1 - b₂)` vanishes
for `α = alphaOpt b₂` and `c = cOfRoot b₂`. -/
theorem alphaOpt_k_deriv_eq_zero {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    let u := 1 - b₂
    let c := cOfRoot b₂
    let α := alphaOpt b₂
    (1 - α) * (1 - c) ^ 2 * (2 * u * ((Real.log (1 - u ^ 2) - Real.log (u ^ 2)) / Real.log 2)) +
      α * (2 - 2 * c - 2 * u) -
      (1 - c) * (binEntropy₂ u + u * ((Real.log (1 - u) - Real.log u) / Real.log 2)) = 0 := by
  intro u c α
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu_pos : 0 < u := by dsimp [u]; linarith [hb₂.2]
  have hc_lo : (38234553 / 100000000 : ℝ) ≤ c := (cOfRoot_gt_38234553 hb₂ hroot).le
  have hlog_pos : 0 ≤ Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2) := by
    apply sub_nonneg.2
    exact Real.log_le_log (sq_pos_of_pos hu_pos) (by dsimp [u]; nlinarith [hb₂.1, hb₂.2])
  have hAB_pos :
      0 < (1 - c) ^ 2 * (2 * u * ((Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2)) -
        2 * (b₂ - c) := by
    have hA_nn : 0 ≤ (1 - c) ^ 2 *
        (2 * u * ((Real.log (2 * b₂ - b₂ ^ 2) - Real.log (u ^ 2)) / Real.log 2)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (div_nonneg hlog_pos hlog2_pos.le))
    have hB_neg : 2 * (b₂ - c) < 0 := by linarith [hb₂.2]
    linarith
  have h1u2 : 1 - u ^ 2 = 2 * b₂ - b₂ ^ 2 := by dsimp [u]; ring
  have h1u : 1 - u = b₂ := by dsimp [u]; ring
  have h2u : 2 - 2 * c - 2 * u = 2 * (b₂ - c) := by dsimp [u]; ring
  rw [h1u2, h1u, h2u]
  have hring : ∀ A B D : ℝ, A - B ≠ 0 →
      (1 - (A - D) / (A - B)) * A + ((A - D) / (A - B)) * B - D = 0 := fun A B D h ↦ by
    field_simp [h]; ring
  have hα_eq : α = _ := alphaOpt_def b₂
  dsimp only [u, c] at hα_eq ⊢
  rw [hα_eq, mul_assoc (1 - _)]
  exact hring _ _ _ hAB_pos.ne'

/-- At any root `b₂ ∈ (0.3294547, 0.3294548)` of `cambieRootFn`, the boundary function `k(1 - b₂)`
vanishes for **every** `α : ℝ` when `c = cOfRoot b₂`. -/
theorem alphaOpt_k_eq_zero {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) (α : ℝ) :
    let u := 1 - b₂
    let c := cOfRoot b₂
    (1 - α) * (1 - c) ^ 2 * binEntropy₂ (u ^ 2) + α * (u * (2 - 2 * c - u)) -
      (1 - c) * (u * binEntropy₂ u) = 0 := by
  intro u c
  have _ := hb₂.1
  have hroot_eq : binEntropy₂ (2 * b₂ - b₂ ^ 2) = binEntropy₂ b₂ * (2 - binEntropy₂ b₂) := by
    rw [cambieRootFn_def] at hroot; linarith
  have hne : 2 - binEntropy₂ b₂ ≠ 0 := by linarith [binEntropy₂_le_one b₂]
  have ha_eq : 1 - aOfRoot b₂ = 1 / (2 - binEntropy₂ b₂) := by
    rw [aOfRoot_def]; field_simp [hne]; ring
  have h2a_eq : 1 - 2 * aOfRoot b₂ = (1 - aOfRoot b₂) * binEntropy₂ b₂ := by
    rw [aOfRoot_def]; field_simp [hne]; ring
  have h1c_eq : 1 - c = (1 - aOfRoot b₂) * u := by
    dsimp [c, u]; rw [cOfRoot_def]; ring
  have h2c_eq : 2 - 2 * c - u = (1 - 2 * aOfRoot b₂) * u := by
    dsimp [c, u]; rw [cOfRoot_def]; ring
  have hu2_ent : binEntropy₂ (u ^ 2) = binEntropy₂ (2 * b₂ - b₂ ^ 2) := by
    rw [← binEntropy₂_one_sub (u ^ 2), show 1 - u ^ 2 = 2 * b₂ - b₂ ^ 2 by dsimp [u]; ring]
  have hu_ent : binEntropy₂ u = binEntropy₂ b₂ := by
    dsimp [u]; exact binEntropy₂_one_sub b₂
  rw [hu2_ent, hu_ent, h1c_eq, h2c_eq, hroot_eq, h2a_eq]
  have h1a2 : (1 - aOfRoot b₂) ^ 2 * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) =
      (1 - aOfRoot b₂) * binEntropy₂ b₂ := by
    rw [ha_eq]; field_simp [hne]
  calc (1 - α) * ((1 - aOfRoot b₂) * u) ^ 2 * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) +
        α * (u * ((1 - aOfRoot b₂) * binEntropy₂ b₂ * u)) -
        (1 - aOfRoot b₂) * u * (u * binEntropy₂ b₂)
      = u ^ 2 * ((1 - α) * ((1 - aOfRoot b₂) ^ 2 * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂))) +
          α * ((1 - aOfRoot b₂) * binEntropy₂ b₂) - (1 - aOfRoot b₂) * binEntropy₂ b₂) := by
        ring
    _ = 0 := by rw [h1a2]; ring

end CambieRoots

section ProductWitness

/-- Three-point probability weights `(a, a, 1 - 2a)` on `Fin 3` realizing the maximally negatively
correlated coupling of two `{b, 1}`-valued marginals (`Pr(p = r = 1) = 0`). -/
def cambieWeight (a : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => a
  | 2 => 1 - 2 * a

@[simp] lemma cambieWeight_zero (a : ℝ) : cambieWeight a 0 = a := by unfold cambieWeight; rfl
@[simp] lemma cambieWeight_one (a : ℝ) : cambieWeight a 1 = a := by unfold cambieWeight; rfl
@[simp] lemma cambieWeight_two (a : ℝ) : cambieWeight a 2 = 1 - 2 * a := by
  unfold cambieWeight; rfl

lemma cambieWeight_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : Fin 3) :
    0 ≤ cambieWeight a i := by
  fin_cases i <;> simp <;> linarith [ha.1, ha.2]

lemma sum_cambieWeight (a : ℝ) : ∑ i : Fin 3, cambieWeight a i = 1 := by
  rw [Fin.sum_univ_three]; simp; ring

/-- First coordinate value `p₁(i) = 1` if `i = 0`, else `b`, on `Fin 3`. -/
def cambieValP₁ (b : ℝ) (i : Fin 3) : ℝ := if i = 0 then 1 else b

/-- Coupled coordinate value `r₁(i) = 1` if `i = 1`, else `b`, on `Fin 3`. -/
def cambieValR₁ (b : ℝ) (i : Fin 3) : ℝ := if i = 1 then 1 else b

@[simp] lemma cambieValP₁_zero (b : ℝ) : cambieValP₁ b 0 = 1 := by unfold cambieValP₁; rfl
@[simp] lemma cambieValP₁_one (b : ℝ) : cambieValP₁ b 1 = b := by unfold cambieValP₁; rfl
@[simp] lemma cambieValP₁_two (b : ℝ) : cambieValP₁ b 2 = b := by unfold cambieValP₁; rfl

@[simp] lemma cambieValR₁_zero (b : ℝ) : cambieValR₁ b 0 = b := by unfold cambieValR₁; rfl
@[simp] lemma cambieValR₁_one (b : ℝ) : cambieValR₁ b 1 = 1 := by unfold cambieValR₁; rfl
@[simp] lemma cambieValR₁_two (b : ℝ) : cambieValR₁ b 2 = b := by unfold cambieValR₁; rfl

/-- First random variable `p(i, j) = if i = 0 then 1 else b` on `Fin 3 × Fin 3`. -/
def cambieRVP (b : ℝ) (ω : Fin 3 × Fin 3) : ℝ := cambieValP₁ b ω.1

/-- Independent copy `q(i, j) = if j = 0 then 1 else b` on `Fin 3 × Fin 3`. -/
def cambieRVQ (b : ℝ) (ω : Fin 3 × Fin 3) : ℝ := cambieValP₁ b ω.2

/-- Negatively correlated copy `r(i, j) = if i = 1 then 1 else b` on `Fin 3 × Fin 3`. -/
def cambieRVR (b : ℝ) (ω : Fin 3 × Fin 3) : ℝ := cambieValR₁ b ω.1

theorem cambieRV_p_def (b : ℝ) (ω : Fin 3 × Fin 3) :
    cambieRVP b ω = if ω.1 = 0 then 1 else b := by unfold cambieRVP cambieValP₁; rfl

theorem cambieRV_q_def (b : ℝ) (ω : Fin 3 × Fin 3) :
    cambieRVQ b ω = if ω.2 = 0 then 1 else b := by unfold cambieRVQ cambieValP₁; rfl

theorem cambieRV_r_def (b : ℝ) (ω : Fin 3 × Fin 3) :
    cambieRVR b ω = if ω.1 = 1 then 1 else b := by unfold cambieRVR cambieValR₁; rfl

/-- Weighted discrete measure `∑ i : Fin 3, w_i δ_i` on `Fin 3`. -/
noncomputable def cambieMarginalMeasure (a : ℝ) : Measure (Fin 3) :=
  ∑ i : Fin 3, ENNReal.ofReal (cambieWeight a i) • Measure.dirac i

/-- Product measure on `Fin 3 × Fin 3` assigning weight `w_i w_j` to `(i, j)`. -/
noncomputable def cambieProdMeasure (a : ℝ) : Measure (Fin 3 × Fin 3) :=
  (cambieMarginalMeasure a).prod (cambieMarginalMeasure a)

private lemma cambieMarginalMeasure_apply (a : ℝ) (s : Set (Fin 3)) :
    cambieMarginalMeasure a s =
      ∑ i : Fin 3, ENNReal.ofReal (cambieWeight a i) * s.indicator 1 i := by
  simp [cambieMarginalMeasure, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s))]

private lemma cambieMarginalMeasure_singleton (a : ℝ) (i : Fin 3) :
    cambieMarginalMeasure a {i} = ENNReal.ofReal (cambieWeight a i) := by
  rw [cambieMarginalMeasure_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem isProbabilityMeasure_cambieMarginalMeasure {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsProbabilityMeasure (cambieMarginalMeasure a) := by
  refine ⟨?_⟩
  rw [cambieMarginalMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ cambieWeight_nonneg ha i),
    sum_cambieWeight, ENNReal.ofReal_one]

theorem isProbabilityMeasure_cambieProdMeasure {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsProbabilityMeasure (cambieProdMeasure a) := by
  have := isProbabilityMeasure_cambieMarginalMeasure ha
  unfold cambieProdMeasure; infer_instance

lemma cambieProdMeasure_singleton {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (ω : Fin 3 × Fin 3) :
    cambieProdMeasure a {ω} = ENNReal.ofReal (cambieWeight a ω.1 * cambieWeight a ω.2) := by
  have := isProbabilityMeasure_cambieMarginalMeasure ha
  have hsing : ({ω} : Set (Fin 3 × Fin 3)) = {ω.1} ×ˢ {ω.2} := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  unfold cambieProdMeasure
  rw [hsing, Measure.prod_prod, cambieMarginalMeasure_singleton, cambieMarginalMeasure_singleton,
    ← ENNReal.ofReal_mul (cambieWeight_nonneg ha ω.1)]

lemma integral_cambieProdMeasure {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (F : Fin 3 × Fin 3 → ℝ) :
    ∫ ω, F ω ∂cambieProdMeasure a =
      ∑ i : Fin 3, ∑ j : Fin 3, cambieWeight a i * cambieWeight a j * F (i, j) := by
  have := isProbabilityMeasure_cambieProdMeasure ha
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measureReal_def, cambieProdMeasure_singleton ha (i, j),
    ENNReal.toReal_ofReal (mul_nonneg (cambieWeight_nonneg ha i) (cambieWeight_nonneg ha j)),
    smul_eq_mul]

private lemma measurable_cambieRVP (b : ℝ) : Measurable (cambieRVP b) := Measurable.of_discrete
private lemma measurable_cambieRVQ (b : ℝ) : Measurable (cambieRVQ b) := Measurable.of_discrete
private lemma measurable_cambieRVR (b : ℝ) : Measurable (cambieRVR b) := Measurable.of_discrete

lemma cambieValP₁_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    cambieValP₁ b i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> simp [hb.1, hb.2]

lemma cambieValR₁_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    cambieValR₁ b i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> simp [hb.1, hb.2]

lemma cambieRV_p_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (ω : Fin 3 × Fin 3) :
    cambieRVP b ω ∈ Set.Icc (0 : ℝ) 1 := cambieValP₁_mem_Icc hb ω.1

lemma cambieRV_q_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (ω : Fin 3 × Fin 3) :
    cambieRVQ b ω ∈ Set.Icc (0 : ℝ) 1 := cambieValP₁_mem_Icc hb ω.2

lemma cambieRV_r_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (ω : Fin 3 × Fin 3) :
    cambieRVR b ω ∈ Set.Icc (0 : ℝ) 1 := cambieValR₁_mem_Icc hb ω.1

lemma indepFun_cambieRV_p_q {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (b : ℝ) :
    IndepFun (cambieRVP b) (cambieRVQ b) (cambieProdMeasure a) := by
  have := isProbabilityMeasure_cambieMarginalMeasure ha
  unfold cambieProdMeasure cambieRVP cambieRVQ
  exact ProbabilityTheory.indepFun_prod Measurable.of_discrete Measurable.of_discrete

lemma identDistrib_cambieRV_p_q {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (b : ℝ) :
    IdentDistrib (cambieRVP b) (cambieRVQ b) (cambieProdMeasure a) (cambieProdMeasure a) := by
  have := isProbabilityMeasure_cambieMarginalMeasure ha
  have hp_meas : Measurable (cambieValP₁ b) := Measurable.of_discrete
  refine ⟨(measurable_cambieRVP b).aemeasurable, (measurable_cambieRVQ b).aemeasurable, ?_⟩
  have h1 : (cambieProdMeasure a).map (cambieRVP b) =
      ((cambieProdMeasure a).fst).map (cambieValP₁ b) := by
    rw [Measure.fst, Measure.map_map hp_meas measurable_fst]; rfl
  have h2 : (cambieProdMeasure a).map (cambieRVQ b) =
      ((cambieProdMeasure a).snd).map (cambieValP₁ b) := by
    rw [Measure.snd, Measure.map_map hp_meas measurable_snd]; rfl
  rw [h1, h2]; unfold cambieProdMeasure; rw [Measure.fst_prod, Measure.snd_prod]

lemma filter_sum_cambieValP₁_eq_R₁ (a b x : ℝ) :
    (Finset.univ.filter fun i : Fin 3 ↦ cambieValP₁ b i = x).sum (cambieWeight a) =
      (Finset.univ.filter fun i : Fin 3 ↦ cambieValR₁ b i = x).sum (cambieWeight a) := by
  simp only [Finset.sum_filter, Fin.sum_univ_three, cambieValP₁_zero, cambieValP₁_one,
    cambieValP₁_two, cambieValR₁_zero, cambieValR₁_one, cambieValR₁_two, cambieWeight_zero,
    cambieWeight_one, cambieWeight_two]
  ring

lemma identDistrib_cambieRV_p_r {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (b : ℝ) :
    IdentDistrib (cambieRVP b) (cambieRVR b) (cambieProdMeasure a) (cambieProdMeasure a) := by
  have := isProbabilityMeasure_cambieMarginalMeasure ha
  have hp_meas : Measurable (cambieValP₁ b) := Measurable.of_discrete
  have hr_meas : Measurable (cambieValR₁ b) := Measurable.of_discrete
  refine ⟨(measurable_cambieRVP b).aemeasurable, (measurable_cambieRVR b).aemeasurable, ?_⟩
  have h1 : (cambieProdMeasure a).map (cambieRVP b) =
      ((cambieProdMeasure a).fst).map (cambieValP₁ b) := by
    rw [Measure.fst, Measure.map_map hp_meas measurable_fst]; rfl
  have h2 : (cambieProdMeasure a).map (cambieRVR b) =
      ((cambieProdMeasure a).fst).map (cambieValR₁ b) := by
    rw [Measure.fst, Measure.map_map hr_meas measurable_fst]; rfl
  rw [h1, h2]; unfold cambieProdMeasure; rw [Measure.fst_prod]
  ext s hs
  rw [Measure.map_apply hp_meas hs, Measure.map_apply hr_meas hs,
    cambieMarginalMeasure_apply, cambieMarginalMeasure_apply, Fin.sum_univ_three,
    Fin.sum_univ_three]
  by_cases h1s : (1 : ℝ) ∈ s <;> by_cases hbs : b ∈ s <;>
    simp [cambieValP₁, cambieValR₁, h1s, hbs]

/-- Under `cambieProdMeasure a`, the event `{p = 1 ∧ r = 1}` is empty (hence has measure `0`)
whenever `b ≠ 1`. -/
theorem cambieProdMeasure_p_eq_one_and_r_eq_one (a : ℝ) {b : ℝ} (hb : b ≠ 1) :
    cambieProdMeasure a {ω | cambieRVP b ω = 1 ∧ cambieRVR b ω = 1} = 0 := by
  have hemp : {ω : Fin 3 × Fin 3 | cambieRVP b ω = 1 ∧ cambieRVR b ω = 1} = ∅ := by
    ext ⟨i, j⟩; fin_cases i <;> simp [cambieRVP, cambieRVR, hb]
  rw [hemp, measure_empty]

lemma sum_cambieWeight_mul_valP₁ (a b : ℝ) :
    ∑ i : Fin 3, cambieWeight a i * cambieValP₁ b i = a + (1 - a) * b := by
  rw [Fin.sum_univ_three]; simp; ring

/-- Expected value `E[p] = a + (1 - a) b` on `cambieProdMeasure a`. -/
theorem integral_cambieRV_p {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (b : ℝ) :
    ∫ ω, cambieRVP b ω ∂cambieProdMeasure a = a + (1 - a) * b := by
  rw [integral_cambieProdMeasure ha]
  simp only [Fin.sum_univ_three, cambieWeight_zero, cambieWeight_one, cambieWeight_two,
    cambieRVP, cambieValP₁_zero, cambieValP₁_one, cambieValP₁_two]
  ring

/-- The continuous `sawinGap` on `cambieProdMeasure a` coincides with the discrete `Fin 3`
formulation `discreteSawinGap α (cambieWeight a) (cambieValP₁ b) (cambieValR₁ b)`. -/
theorem sawinGap_cambieProdMeasure_eq_discrete {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (α b : ℝ) :
    sawinGap α (cambieProdMeasure a) (cambieRVP b) (cambieRVQ b) (cambieRVR b) =
      discreteSawinGap α (cambieWeight a) (cambieValP₁ b) (cambieValR₁ b) := by
  rw [sawinGap_def, discreteSawinGap_def, integral_cambieProdMeasure ha,
    integral_cambieProdMeasure ha, integral_cambieProdMeasure ha]
  have hrow (g : Fin 3 → ℝ) :
      (∑ i : Fin 3, ∑ j : Fin 3, cambieWeight a i * cambieWeight a j * g i) =
        ∑ i : Fin 3, cambieWeight a i * g i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_cambieWeight, mul_one]
  simp only [cambieRVP, cambieRVQ, cambieRVR, hrow]

/-- Closed-form expression for `sawinGap` on the `Fin 3 × Fin 3` product witness for any
`a, b ∈ [0, 1 / 2]`. -/
theorem sawinGap_cambieProdMeasure {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (α : ℝ) :
    sawinGap α (cambieProdMeasure a) (cambieRVP b) (cambieRVQ b) (cambieRVR b) =
      (1 - α) * ((1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2)) +
        α * ((1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2))) -
          (1 - a) * binEntropy₂ b := by
  have hb_le_one : b ≤ 1 := by linarith [hb.2]
  have h2b : sawinIndepArg b b = 2 * b - b ^ 2 := by rw [sawinIndepArg_def]; ring
  have hdep_bb : sawinDepArg b b = min (2 * b) (1 / 2) := by
    rw [sawinDepArg_eq_min_of_le_half hb.1 hb.2 hb.1 hb.2, two_mul]
  rw [sawinGap_cambieProdMeasure_eq_discrete ha, discreteSawinGap_def]
  simp only [Fin.sum_univ_three, cambieWeight_zero, cambieWeight_one, cambieWeight_two,
    cambieValP₁_zero, cambieValP₁_one, cambieValP₁_two,
    cambieValR₁_zero, cambieValR₁_one, cambieValR₁_two,
    sawinIndepArg_one_left, sawinIndepArg_one_right,
    sawinDepArg_one_left hb_le_one, sawinDepArg_one_right hb_le_one,
    h2b, hdep_bb, binEntropy₂_one]
  ring

/-- Specialization of `sawinGap_cambieProdMeasure` to `b ∈ [0, 1 / 4]`, where
`min (2 * b) (1 / 2) = 2 * b`. -/
theorem sawinGap_cambieProdMeasure_of_le_quarter {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 4)) (α : ℝ) :
    sawinGap α (cambieProdMeasure a) (cambieRVP b) (cambieRVQ b) (cambieRVR b) =
      (1 - α) * ((1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2)) +
        α * ((1 - 2 * a) * binEntropy₂ (2 * b)) -
          (1 - a) * binEntropy₂ b := by
  rw [sawinGap_cambieProdMeasure ha ⟨hb.1, by linarith [hb.2]⟩,
    min_eq_left (by linarith [hb.2])]

/-- Specialization of `sawinGap_cambieProdMeasure` to `b ∈ [1 / 4, 1 / 2]`, where
`min (2 * b) (1 / 2) = 1 / 2` and `binEntropy₂ (1 / 2) = 1`. -/
theorem sawinGap_cambieProdMeasure_of_quarter_le {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) (α : ℝ) :
    sawinGap α (cambieProdMeasure a) (cambieRVP b) (cambieRVQ b) (cambieRVR b) =
      (1 - α) * ((1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2)) +
        α * (1 - 2 * a) -
          (1 - a) * binEntropy₂ b := by
  rw [sawinGap_cambieProdMeasure ha ⟨by linarith [hb.1], hb.2⟩,
    min_eq_right (by linarith [hb.1])]
  have h12 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [h12, binEntropy₂_two_inv, mul_one]

/-- At any root `b₂ ∈ (0.3294547, 0.3294548)` of `cambieRootFn` and weight `a = aOfRoot b₂`,
Sawin's entropy gap vanishes identically for **every** `α : ℝ`. -/
theorem sawinGap_eq_zero_at_root {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) (α : ℝ) :
    sawinGap α (cambieProdMeasure (aOfRoot b₂))
      (cambieRVP b₂) (cambieRVQ b₂) (cambieRVR b₂) = 0 := by
  have ha_Ioo := aOfRoot_mem_Ioo (b := b₂) (by linarith [hb₂.1]) (by linarith [hb₂.2])
  have ha_Icc : aOfRoot b₂ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩
  have hb_Icc : b₂ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩
  rw [sawinGap_cambieProdMeasure_of_quarter_le ha_Icc hb_Icc]
  have hroot_eq : binEntropy₂ (2 * b₂ - b₂ ^ 2) = binEntropy₂ b₂ * (2 - binEntropy₂ b₂) := by
    rw [cambieRootFn_def] at hroot; linarith
  have hne : 2 - binEntropy₂ b₂ ≠ 0 := (two_sub_binEntropy₂_pos b₂).ne'
  have hind : (1 - aOfRoot b₂) ^ 2 * binEntropy₂ (2 * b₂ - b₂ ^ 2) =
      (1 - aOfRoot b₂) * binEntropy₂ b₂ := by
    rw [hroot_eq, one_sub_aOfRoot]; field_simp [hne]
  rw [hind, one_sub_two_mul_aOfRoot]
  ring

end ProductWitness

section UpperBoundRefutation

private lemma sawinInequality_zero_of_ulift.{u} {α c : ℝ} (h : SawinInequality.{u} α c) :
    SawinInequality.{0} α c := by
  rw [sawinInequality_iff] at h ⊢
  intro Ω _ P _ p q r hp hq hr hp0 hq0 hr0 hpq hpr hind hlt
  let e : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let P' : Measure (ULift.{u} Ω) := P.map e.symm
  have _ : IsProbabilityMeasure P' :=
    ⟨by rw [Measure.map_apply e.symm.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have hp' : Measurable (p ∘ e) := hp.comp e.measurable
  have hq' : Measurable (q ∘ e) := hq.comp e.measurable
  have hr' : Measurable (r ∘ e) := hr.comp e.measurable
  have hmapP : P'.map e = P := by
    dsimp only [P']
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp
  have hpq' : IdentDistrib (p ∘ e) (q ∘ e) P' P' := by
    refine ⟨hp'.aemeasurable, hq'.aemeasurable, ?_⟩
    rw [← Measure.map_map hp e.measurable, ← Measure.map_map hq e.measurable, hmapP]
    exact hpq.map_eq
  have hpr' : IdentDistrib (p ∘ e) (r ∘ e) P' P' := by
    refine ⟨hp'.aemeasurable, hr'.aemeasurable, ?_⟩
    rw [← Measure.map_map hp e.measurable, ← Measure.map_map hr e.measurable, hmapP]
    exact hpr.map_eq
  have hind' : IndepFun (p ∘ e) (q ∘ e) P' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hp'.aemeasurable hq'.aemeasurable]
    have hcomp : (fun x : ULift.{u} Ω ↦ ((p ∘ e) x, (q ∘ e) x)) =
        (fun ω ↦ (p ω, q ω)) ∘ e := rfl
    rw [hcomp, ← Measure.map_map (hp.prodMk hq) e.measurable,
      ← Measure.map_map hp e.measurable, ← Measure.map_map hq e.measurable, hmapP]
    exact (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hq.aemeasurable).1 hind
  have hint_eq : ∀ f : Ω → ℝ, Measurable f → ∫ x, f (e x) ∂P' = ∫ ω, f ω ∂P :=
    fun f hf ↦ by rw [← integral_map e.measurable.aemeasurable hf.aestronglyMeasurable, hmapP]
  have hlt' : ∫ x, (p ∘ e) x ∂P' < c := by
    simpa [Function.comp_apply] using (hint_eq p hp).symm ▸ hlt
  have hgap := h P' (p ∘ e) (q ∘ e) (r ∘ e) hp' hq' hr'
    (fun x ↦ hp0 _) (fun x ↦ hq0 _) (fun x ↦ hr0 _) hpq' hpr' hind' hlt'
  have h1 : ∫ x, binEntropy₂ (sawinIndepArg (p (e x)) (q (e x))) ∂P' =
      ∫ ω, binEntropy₂ (sawinIndepArg (p ω) (q ω)) ∂P :=
    hint_eq (fun ω ↦ binEntropy₂ (sawinIndepArg (p ω) (q ω)))
      (binEntropy₂_continuous.measurable.comp (by
        simp only [sawinIndepArg_def]; exact (hp.add hq).sub (hp.mul hq)))
  have h2 : ∫ x, binEntropy₂ (sawinDepArg (p (e x)) (r (e x))) ∂P' =
      ∫ ω, binEntropy₂ (sawinDepArg (p ω) (r ω)) ∂P :=
    hint_eq (fun ω ↦ binEntropy₂ (sawinDepArg (p ω) (r ω)))
      (binEntropy₂_continuous.measurable.comp (by
        simp only [sawinDepArg_def]
        exact hp.max (hr.max ((hp.add hr).min measurable_const))))
  have h3 : ∫ x, binEntropy₂ (p (e x)) ∂P' = ∫ ω, binEntropy₂ (p ω) ∂P :=
    hint_eq (fun ω ↦ binEntropy₂ (p ω)) (binEntropy₂_continuous.measurable.comp hp)
  simpa only [sawinGap_def, Function.comp_apply, h1, h2, h3] using hgap

private lemma discreteSawinInequality_zero_of_ulift.{u} {α c : ℝ}
    (h : DiscreteSawinInequality.{u} α c) : DiscreteSawinInequality.{0} α c := by
  rw [discreteSawinInequality_iff] at h ⊢
  intro ι _ w p r hw0 hw1 hp hr hmarg hmean
  let e := Equiv.ulift.{u, 0} (α := ι)
  have hgap := h (w ∘ e) (p ∘ e) (r ∘ e) (fun x ↦ hw0 _)
    (by simpa [Function.comp_apply] using (Equiv.sum_comp e w).trans hw1)
    (fun x ↦ hp _) (fun x ↦ hr _)
    (fun x ↦ by
      simp only [Finset.sum_filter, Function.comp_apply]
      rw [Equiv.sum_comp e (fun i ↦ if p i = x then w i else 0),
        Equiv.sum_comp e (fun i ↦ if r i = x then w i else 0)]
      simpa [Finset.sum_filter] using hmarg x)
    (by
      have hm := Equiv.sum_comp e (fun i ↦ w i * p i)
      simpa [Function.comp_apply] using hm.le.trans hmean)
  have hsum1 : ∑ i : ULift.{u} ι, ∑ j : ULift.{u} ι,
      w (e i) * w (e j) * binEntropy₂ (sawinIndepArg (p (e i)) (p (e j))) =
      ∑ i : ι, ∑ j : ι, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j)) := by
    have hin : ∀ i : ι, (∑ j : ULift.{u} ι,
        w i * w (e j) * binEntropy₂ (sawinIndepArg (p i) (p (e j)))) =
        ∑ j : ι, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j)) := fun i ↦
      Equiv.sum_comp e (fun j ↦ w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j)))
    rw [Equiv.sum_comp e (fun i ↦ ∑ j : ULift.{u} ι,
      w i * w (e j) * binEntropy₂ (sawinIndepArg (p i) (p (e j))))]
    exact Finset.sum_congr rfl fun i _ ↦ hin i
  have hsum2 : ∑ i : ULift.{u} ι, w (e i) * binEntropy₂ (sawinDepArg (p (e i)) (r (e i))) =
      ∑ i : ι, w i * binEntropy₂ (sawinDepArg (p i) (r i)) :=
    Equiv.sum_comp e (fun i ↦ w i * binEntropy₂ (sawinDepArg (p i) (r i)))
  have hsum3 : ∑ i : ULift.{u} ι, w (e i) * binEntropy₂ (p (e i)) =
      ∑ i : ι, w i * binEntropy₂ (p i) :=
    Equiv.sum_comp e (fun i ↦ w i * binEntropy₂ (p i))
  simpa only [discreteSawinGap_def, Function.comp_apply, hsum1, hsum2, hsum3] using hgap

private lemma not_sawin_and_discrete_of_witness.{u} {α c a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hexp : a + (1 - a) * b < c)
    (hgap : sawinGap α (cambieProdMeasure a) (cambieRVP b) (cambieRVQ b) (cambieRVR b) < 0) :
    ¬ SawinInequality.{u} α c ∧ ¬ DiscreteSawinInequality.{u} α c := by
  have hb01 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
  constructor
  · intro hsawin_u
    have hsawin := sawinInequality_zero_of_ulift hsawin_u
    rw [sawinInequality_iff] at hsawin
    have := isProbabilityMeasure_cambieProdMeasure ha
    have hge := hsawin (cambieProdMeasure a) (cambieRVP b) (cambieRVQ b) (cambieRVR b)
      (measurable_cambieRVP b) (measurable_cambieRVQ b) (measurable_cambieRVR b)
      (cambieRV_p_mem_Icc hb01) (cambieRV_q_mem_Icc hb01) (cambieRV_r_mem_Icc hb01)
      (identDistrib_cambieRV_p_q ha b) (identDistrib_cambieRV_p_r ha b)
      (indepFun_cambieRV_p_q ha b)
      (by rwa [integral_cambieRV_p ha b])
    linarith
  · intro hdisc_u
    have hdisc := discreteSawinInequality_zero_of_ulift hdisc_u
    rw [discreteSawinInequality_iff] at hdisc
    have hge := hdisc (cambieWeight a) (cambieValP₁ b) (cambieValR₁ b)
      (cambieWeight_nonneg ha) (sum_cambieWeight a)
      (cambieValP₁_mem_Icc hb01) (cambieValR₁_mem_Icc hb01)
      (filter_sum_cambieValP₁_eq_R₁ a b)
      (by rw [sum_cambieWeight_mul_valP₁]; exact hexp.le)
    rw [sawinGap_cambieProdMeasure_eq_discrete ha] at hgap
    linarith

private lemma exists_perturbed_witness_of_gt_cOpt {b₂ c α : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) (hc : cOfRoot b₂ < c) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a ∈ Set.Icc (0 : ℝ) (1 / 2),
      a + (1 - a) * b₂ < c ∧
      sawinGap α (cambieProdMeasure a) (cambieRVP b₂) (cambieRVQ b₂) (cambieRVR b₂) < 0 := by
  have ha₀_Ioo := aOfRoot_mem_Ioo (b := b₂) (by linarith [hb₂.1]) (by linarith [hb₂.2])
  set ε := min (1 / 2 - aOfRoot b₂) ((c - cOfRoot b₂) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith [ha₀_Ioo.2]) (by linarith)
  have hε_le1 : ε ≤ 1 / 2 - aOfRoot b₂ := min_le_left _ _
  have hε_le2 : ε ≤ (c - cOfRoot b₂) / 2 := min_le_right _ _
  set a := aOfRoot b₂ + ε with ha_def
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [ha₀_Ioo.1, ha_def], by linarith [ha_def]⟩
  have hb_Icc : b₂ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩
  refine ⟨a, ha_Icc, ?_, ?_⟩
  · have hexp_eq : a + (1 - a) * b₂ = cOfRoot b₂ + ε * (1 - b₂) := by
      rw [ha_def, cOfRoot_def]; ring
    rw [hexp_eq]; nlinarith [hb₂.1, hb₂.2]
  · rw [sawinGap_cambieProdMeasure_of_quarter_le ha_Icc hb_Icc]
    have hroot_eq : binEntropy₂ (2 * b₂ - b₂ ^ 2) = binEntropy₂ b₂ * (2 - binEntropy₂ b₂) := by
      rw [cambieRootFn_def] at hroot; linarith
    have hh_pos : 0 < binEntropy₂ b₂ :=
      binEntropy₂_pos (by linarith [hb₂.1]) (by linarith [hb₂.2])
    have hden_pos : 0 < 2 - binEntropy₂ b₂ := two_sub_binEntropy₂_pos b₂
    have h1a₀ : (1 - aOfRoot b₂) * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) = binEntropy₂ b₂ := by
      rw [one_sub_aOfRoot]; field_simp [hden_pos.ne']
    have h12a₀ := one_sub_two_mul_aOfRoot b₂
    have hind_diff : (1 - a) ^ 2 * binEntropy₂ (2 * b₂ - b₂ ^ 2) - (1 - a) * binEntropy₂ b₂ =
        -ε * (1 - a) * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) := by
      rw [hroot_eq, ha_def]
      calc (1 - (aOfRoot b₂ + ε)) ^ 2 * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) -
              (1 - (aOfRoot b₂ + ε)) * binEntropy₂ b₂
          = (1 - (aOfRoot b₂ + ε)) *
              ((1 - aOfRoot b₂) * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) - binEntropy₂ b₂ -
                ε * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂))) := by ring
        _ = -ε * (1 - (aOfRoot b₂ + ε)) * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) := by
              rw [h1a₀]; ring
    have hdep_diff : (1 - 2 * a) - (1 - a) * binEntropy₂ b₂ = -ε * (2 - binEntropy₂ b₂) := by
      rw [ha_def]
      calc (1 - 2 * (aOfRoot b₂ + ε)) - (1 - (aOfRoot b₂ + ε)) * binEntropy₂ b₂
          = ((1 - 2 * aOfRoot b₂) - (1 - aOfRoot b₂) * binEntropy₂ b₂) -
              ε * (2 - binEntropy₂ b₂) := by ring
        _ = -ε * (2 - binEntropy₂ b₂) := by rw [h12a₀]; ring
    have hgap_eq :
        (1 - α) * ((1 - a) ^ 2 * binEntropy₂ (2 * b₂ - b₂ ^ 2)) + α * (1 - 2 * a) -
            (1 - a) * binEntropy₂ b₂ =
          (1 - α) * ((1 - a) ^ 2 * binEntropy₂ (2 * b₂ - b₂ ^ 2) - (1 - a) * binEntropy₂ b₂) +
            α * ((1 - 2 * a) - (1 - a) * binEntropy₂ b₂) := by ring
    rw [hgap_eq, hind_diff, hdep_diff]
    have hX : -ε * (1 - a) * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) < 0 := by
      have hpos : 0 < ε * (1 - a) * (binEntropy₂ b₂ * (2 - binEntropy₂ b₂)) :=
        mul_pos (mul_pos hε_pos (by linarith [ha_Icc.2])) (mul_pos hh_pos hden_pos)
      linarith
    have hY : -ε * (2 - binEntropy₂ b₂) < 0 := by nlinarith
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · simpa using hX
    · exact add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hα.2) hX.le)
        (mul_neg_of_pos_of_neg hα0 hY)

/-- Perturbing `a = aOfRoot b₂ + ε` refutes `SawinInequality α c` for every `c > cOfRoot b₂`
and every `α ∈ [0, 1]`. -/
theorem not_sawinInequality_of_gt_cOpt.{u} {b₂ c α : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) (hc : cOfRoot b₂ < c) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ¬ SawinInequality.{u} α c := by
  obtain ⟨a, ha, hexp, hgap⟩ := exists_perturbed_witness_of_gt_cOpt hb₂ hroot hc hα
  exact (not_sawin_and_discrete_of_witness.{u} ha ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩
    hexp hgap).1

/-- Perturbing `a = aOfRoot b₂ + ε` refutes `DiscreteSawinInequality α c` for every
`c > cOfRoot b₂` and every `α ∈ [0, 1]`. -/
theorem not_discreteSawinInequality_of_gt_cOpt.{u} {b₂ c α : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) (hc : cOfRoot b₂ < c) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ¬ DiscreteSawinInequality.{u} α c := by
  obtain ⟨a, ha, hexp, hgap⟩ := exists_perturbed_witness_of_gt_cOpt hb₂ hroot hc hα
  exact (not_sawin_and_discrete_of_witness.{u} ha ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩
    hexp hgap).2

/-- Weak-inequality corollary: `SawinInequalityLe α c` also fails for every `c > cOfRoot b₂` and
`α ∈ [0, 1]`. -/
theorem not_sawinInequalityLe_of_gt_cOpt.{u} {b₂ c α : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) (hc : cOfRoot b₂ < c) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ¬ SawinInequalityLe.{u} α c :=
  fun h ↦ not_sawinInequality_of_gt_cOpt.{u} hb₂ hroot hc hα h.to_lt

end UpperBoundRefutation

section LinearCombinationNecessity

private lemma thirtySeven_hundredths_lt_gilmer : (37 / 100 : ℝ) < (3 - Real.sqrt 5) / 2 := by
  have hsq : Real.sqrt 5 < 113 / 50 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma gilmer_lt_c₀ : (3 - Real.sqrt 5) / 2 < (c₀ : ℝ) := by
  have hsq : (1118 / 500 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hc₀_val : c₀ = 3823455 / 10000000 := rfl
  have hc : (3 - (1118 / 500 : ℝ)) / 2 < (c₀ : ℝ) := by rw [hc₀_val]; norm_num
  linarith

/-- At `b = 1 / 4` and `a = aOfRoot (1 / 4) + 1 / 1000`, the expectation `E[p]` is strictly less
than `0.37` while the pure dependent entropy gap (`α = 1`) is strictly negative. -/
theorem quarter_witness_alpha_one :
    let a := aOfRoot (1 / 4) + 1 / 1000
    a ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ a + (1 - a) * (1 / 4) < 37 / 100 ∧
      sawinGap 1 (cambieProdMeasure a)
        (cambieRVP (1 / 4)) (cambieRVQ (1 / 4)) (cambieRVR (1 / 4)) < 0 := by
  dsimp only; set a := aOfRoot (1 / 4) + 1 / 1000 with ha_def
  have hh_lo := binEntropy₂_ge_of_scales (1 / 4) (811 / 1000) (-2) (-1) 5
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
    (by dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hden : 0 < 2 - binEntropy₂ (1 / 4 : ℝ) := two_sub_binEntropy₂_pos (1 / 4)
  have ha₀_pos := (aOfRoot_mem_Ioo (b := 1 / 4) (by norm_num) (by norm_num)).1
  have ha₀_up : aOfRoot (1 / 4) ≤ ((1 : ℝ) - 811 / 1000) / (2 - 811 / 1000) := by
    rw [aOfRoot_def, div_le_iff₀ hden]; nlinarith
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ha_def], by linarith [ha_def]⟩
  refine ⟨ha_Icc, by linarith [ha_def], ?_⟩
  rw [sawinGap_cambieProdMeasure_of_quarter_le ha_Icc ⟨le_rfl, by norm_num⟩]
  have hcalc : (1 - (1 : ℝ)) * ((1 - a) ^ 2 * binEntropy₂ (2 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2)) +
      1 * (1 - 2 * a) - (1 - a) * binEntropy₂ (1 / 4) =
      -(1 / 1000 : ℝ) * (2 - binEntropy₂ (1 / 4)) := by
    rw [ha_def]
    linear_combination one_sub_two_mul_aOfRoot (1 / 4)
  rw [hcalc]; linarith

/-- Using only the dependent term (`α = 1`) already fails below `0.37`, hence cannot even recover
Gilmer's constant `(3 - √5) / 2`. -/
theorem not_sawinInequality_alpha_one_gilmer.{u} :
    ¬ SawinInequality.{u} 1 ((3 - Real.sqrt 5) / 2) := by
  obtain ⟨ha, hexp, hgap⟩ := quarter_witness_alpha_one
  exact (not_sawin_and_discrete_of_witness.{u} ha ⟨by norm_num, by norm_num⟩
    (hexp.trans thirtySeven_hundredths_lt_gilmer) hgap).1

/-- Using only the dependent term (`α = 1`) fails at Cambie's threshold `c₀ = 0.3823455`. -/
theorem not_sawinInequality_alpha_one_quarter.{u} :
    ¬ SawinInequality.{u} 1 c₀ := by
  obtain ⟨ha, hexp, hgap⟩ := quarter_witness_alpha_one
  exact (not_sawin_and_discrete_of_witness.{u} ha ⟨by norm_num, by norm_num⟩
    ((hexp.trans thirtySeven_hundredths_lt_gilmer).trans gilmer_lt_c₀) hgap).1

/-- Using only the independent term (`α = 0`) fails at `c₀ = 0.3823455`, witnessed by perturbing
Gilmer's point `b = (3 - √5) / 2` (where `2b - b² = 1 - b`) with `a = 1 / 10000`. -/
theorem not_sawinInequality_alpha_zero.{u} :
    ¬ SawinInequality.{u} 0 c₀ := by
  set b : ℝ := (3 - Real.sqrt 5) / 2 with hb_def
  set a : ℝ := 1 / 10000 with ha_def
  have hsqrt_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt 5 < 113 / 50 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb_pos : 0 < b := by linarith [hb_def]
  have hb_lt : b < 382 / 1000 := by linarith [hb_def]
  have hb_Icc : b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hb_pos.le, by linarith⟩
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num [ha_def], by norm_num [ha_def]⟩
  have hexp : a + (1 - a) * b < (c₀ : ℝ) := by
    have hc₀_val : c₀ = 3823455 / 10000000 := rfl
    have hc : (1 / 10000 : ℝ) + (1 - 1 / 10000) * (382 / 1000) < (c₀ : ℝ) := by
      rw [hc₀_val]; norm_num
    rw [ha_def]; linarith
  have h2b : 2 * b - b ^ 2 = 1 - b := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [hb_def]; nlinarith
  have hgap : sawinGap 0 (cambieProdMeasure a)
      (cambieRVP b) (cambieRVQ b) (cambieRVR b) < 0 := by
    rw [sawinGap_cambieProdMeasure ha_Icc hb_Icc, h2b, binEntropy₂_one_sub]
    have hh_pos : 0 < binEntropy₂ b := binEntropy₂_pos hb_pos (by linarith)
    have halg : (1 - (0 : ℝ)) * ((1 - a) ^ 2 * binEntropy₂ b) +
        0 * ((1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2))) - (1 - a) * binEntropy₂ b =
        -a * (1 - a) * binEntropy₂ b := by ring
    rw [halg]
    have hcoeff : 0 < a * (1 - a) := by rw [ha_def]; norm_num
    nlinarith
  exact (not_sawin_and_discrete_of_witness.{u} ha_Icc hb_Icc hexp hgap).1

end LinearCombinationNecessity

end Papers.arxiv_2212_12500

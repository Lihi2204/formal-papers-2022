module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2209_01523.HastingsMcLeodUniqueness
public import Papers.arxiv_2209_01523.RealAnalyticExtension
public import Papers.arxiv_2209_01523.Tritronquee

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Perturbed Second Painlevé Equation: Parameter Trichotomy, Uniqueness, and Non-Vacuity

Explicit parameter-uniqueness formulation (`lemma_hm_param_eq`), sharp shooting-set
characterization (`hmNegSet μ = Set.Ioo 0 kStar`, `hmBlowUpSet μ = Set.Ioi kStar`), complete
parameter trichotomy around the critical value `kStar`, the `μ = 1` supercritical non-convexity
counterexample (`exists_supercritical_not_convex_mu_one`), and concrete non-vacuity checks at
`μ = 3`, `μ = 2`, `μ = 1`, and for the coupled electro-diffusion model of Appendix A for Holroyd
and Joshi (`arXiv:2209.01523v1`), *On the Perturbed Second Painlevé Equation*, under standard Lean
axioms (`arXiv:2209.01523`, Section 4.2 Lemma 4.11, Remark 4.12, Theorem 4.2,
Proposition 3.7, Appendix A).
-/

public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2209_01523

/-! ### 1. Parameter Uniqueness and Sharp Shooting Trichotomy -/

/-- For every odd `μ`, two real Hastings--McLeod-type solutions with `+∞` scaling parameters `k₁`
and `k₂` must have `k₁ = k₂`. -/
theorem lemma_hm_param_eq {μ : ℕ} (hμ : Odd μ) {k₁ k₂ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsRealHastingsMcLeodType μ y₁) (hy₂ : IsRealHastingsMcLeodType μ y₂)
    (ht₁ : Tendsto (fun x ↦ y₁ x / genAiryF μ x) atTop (𝓝 k₁))
    (ht₂ : Tendsto (fun x ↦ y₂ x / genAiryF μ x) atTop (𝓝 k₂)) : k₁ = k₂ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isRealHastingsMcLeodType_of_odd hμ
  have h12 : y₁ = y₂ := (huniq y₁ hy₁).trans (huniq y₂ hy₂).symm
  rw [h12] at ht₁
  exact tendsto_nhds_unique ht₁ ht₂

/-- For every odd `μ`, two complex-line Hastings--McLeod-type solutions with `+∞` scaling
parameters `k₁` and `k₂` must have `k₁ = k₂`. -/
theorem lemma_hm_param_eq_complex {μ : ℕ} (hμ : Odd μ) {k₁ k₂ : ℝ} {y₁ y₂ : ℝ → ℂ}
    (hy₁ : IsHastingsMcLeodType μ y₁) (hy₂ : IsHastingsMcLeodType μ y₂)
    (ht₁ : Tendsto (fun x ↦ y₁ x / (genAiryF μ x : ℂ)) atTop (𝓝 (k₁ : ℂ)))
    (ht₂ : Tendsto (fun x ↦ y₂ x / (genAiryF μ x : ℂ)) atTop (𝓝 (k₂ : ℂ))) : k₁ = k₂ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isHastingsMcLeodType_of_odd hμ
  have h12 : y₁ = y₂ := (huniq y₁ hy₁).trans (huniq y₂ hy₂).symm
  rw [h12] at ht₁
  exact Complex.ofReal_injective (tendsto_nhds_unique ht₁ ht₂)

/-- For every odd `μ`, there exists a unique positive parameter `kStar` whose decaying solution
`decayingSol μ kStar` is a real Hastings--McLeod-type solution. -/
theorem existsUnique_hmCriticalParam {μ : ℕ} (hμ : Odd μ) :
    ∃! kStar : ℝ, 0 < kStar ∧ IsRealHastingsMcLeodType μ (decayingSol μ kStar) := by
  obtain ⟨kStar, hkStar, _, _, hbotStar, _, hposStar⟩ := exists_global_pos_decayingSol_of_odd hμ
  refine ⟨kStar, ⟨hkStar, isRealHastingsMcLeodType_decayingSol_of_global_pos hμ hkStar
    hbotStar hposStar⟩, fun k ⟨_, hkHM⟩ ↦ ?_⟩
  exact lemma_hm_param_eq hμ hkHM
    (isRealHastingsMcLeodType_decayingSol_of_global_pos hμ hkStar hbotStar hposStar)
    (tendsto_decayingSol_div_genAiryF μ k) (tendsto_decayingSol_div_genAiryF μ kStar)

private lemma hmCritical_global_pos {μ : ℕ} (hμ : Odd μ) {kStar : ℝ}
    (hHM : IsRealHastingsMcLeodType μ (decayingSol μ kStar)) :
    decayingSingPoint μ kStar = ⊥ ∧ (∀ x : ℝ, 0 < decayingSol μ kStar x) ∧
      (∀ x : ℝ, deriv (decayingSol μ kStar) x < 0) := by
  obtain ⟨k₀, hk₀, _, _, hbot₀, _, hpos₀⟩ := exists_global_pos_decayingSol_of_odd hμ
  have hHM₀ := isRealHastingsMcLeodType_decayingSol_of_global_pos hμ hk₀ hbot₀ hpos₀
  have heq : kStar = k₀ := lemma_hm_param_eq hμ hHM hHM₀
    (tendsto_decayingSol_div_genAiryF μ kStar) (tendsto_decayingSol_div_genAiryF μ k₀)
  subst heq
  exact ⟨hbot₀, hpos₀, strictAnti_decayingSol_of_nonneg_global hμ hk₀ hbot₀ hpos₀⟩

private lemma decayingSol_pos_of_nonneg_global {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hnn : ∀ x : ℝ, 0 ≤ decayingSol μ k x) :
    ∀ x : ℝ, 0 < decayingSol μ k x := by
  intro x
  rcases lt_or_eq_of_le (hnn x) with hpos | h0
  · exact hpos
  · exfalso
    let y := decayingSol μ k
    have hy_ode : IsRealPainleveIIMu μ y := isRealPainleveIIMu_decayingSol_of_eq_bot μ hbot
    have hmin : IsMinOn y Set.univ x := fun t _ ↦ by
      change y x ≤ y t; dsimp only [y]; rw [← h0]; exact hnn t
    have hdy0 : deriv y x = 0 := (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
    have hEx0 : painleveEnergy μ y x = 0 := by
      simp [painleveEnergy_apply, hdy0, y, ← h0]
    have hμ1 : 1 ≤ μ := hμ.pos
    have hV_hd : ∀ t : ℝ, HasDerivAt (painleveEnergy μ y) (-(μ : ℝ) * t ^ (μ - 1) * y t ^ 2) t :=
      fun t ↦ hasDerivAt_painleveEnergy hμ1 hy_ode t
    have hV_nonpos : ∀ t : ℝ, deriv (painleveEnergy μ y) t ≤ 0 := fun t ↦ by
      rw [(hV_hd t).deriv]
      obtain ⟨m, rfl⟩ := hμ
      rw [Nat.add_sub_cancel, pow_mul]
      have hsq1 : 0 ≤ (t ^ 2) ^ m := pow_nonneg (sq_nonneg t) m
      have hsq2 : 0 ≤ y t ^ 2 := sq_nonneg (y t)
      have hμ_nn : (0 : ℝ) ≤ (2 * m + 1 : ℕ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hμ_nn hsq1]
    have hV_anti : Antitone (painleveEnergy μ y) :=
      antitone_of_deriv_nonpos (fun t ↦ (hV_hd t).differentiableAt) hV_nonpos
    set a : ℝ := max x 1
    have hxa : x ≤ a := le_max_left x 1
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right x 1)
    have hdom_all : ∀ t : ℝ, t ∈ decayingDomain μ k :=
      fun t ↦ (decayingDomain_eq_univ_iff.mpr hbot) ▸ Set.mem_univ t
    have hV_strict : StrictAntiOn (painleveEnergy μ y) (Set.Icc a (a + 1)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a (a + 1))
        (fun t _ ↦ (hV_hd t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := ha_pos.trans ht.1
      have hyt_pos : 0 < y t := decayingSol_pos_of_pos μ hk (hdom_all t) ht_pos
      rw [(hV_hd t).deriv]
      have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ.pos
      have hpow_pos : 0 < t ^ (μ - 1) := pow_pos ht_pos _
      have hsq_pos : 0 < y t ^ 2 := sq_pos_of_pos hyt_pos
      nlinarith [mul_pos hμ_pos hpow_pos]
    have hV_a1_nn : 0 ≤ painleveEnergy μ y (a + 1) :=
      le_of_tendsto (tendsto_painleveEnergy_atTop μ k)
        (Filter.eventually_atTop.mpr ⟨a + 1, fun t ht ↦ hV_anti ht⟩)
    have hV_lt : painleveEnergy μ y (a + 1) < painleveEnergy μ y a :=
      hV_strict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hV_le : painleveEnergy μ y a ≤ painleveEnergy μ y x := hV_anti hxa
    linarith

/-- Exact characterization of the negative-crossing set `S₂` for odd `μ`:
`hmNegSet μ = Set.Ioo 0 kStar`. -/
theorem hmNegSet_eq_Ioo {μ : ℕ} (hμ : Odd μ) {kStar : ℝ} (hkStar : 0 < kStar)
    (hHM : IsRealHastingsMcLeodType μ (decayingSol μ kStar)) :
    hmNegSet μ = Set.Ioo 0 kStar := by
  obtain ⟨hbotStar, hposStar, _⟩ := hmCritical_global_pos hμ hHM
  ext k; simp only [mem_hmNegSet_iff, Set.mem_Ioo]; constructor
  · rintro ⟨hk, x, hx_dom, hneg⟩
    refine ⟨hk, ?_⟩
    rcases lt_trichotomy k kStar with hlt | rfl | hgt
    · exact hlt
    · exact absurd (hposStar x) (not_lt.mpr hneg.le)
    · have := (decayingSol_gt_of_gt_global_pos hμ hbotStar hposStar hgt x hx_dom).1
      linarith [hposStar x]
  · rintro ⟨hk, hlt⟩
    obtain ⟨hbot_k, _⟩ := abs_decayingSol_lt_of_lt_global_pos hμ hk hlt hbotStar hposStar
    refine ⟨hk, ?_⟩
    by_contra hno
    push Not at hno
    have hdom_all : ∀ x : ℝ, x ∈ decayingDomain μ k :=
      fun x ↦ (decayingDomain_eq_univ_iff.mpr hbot_k) ▸ Set.mem_univ x
    have hpos_k : ∀ x : ℝ, 0 < decayingSol μ k x :=
      decayingSol_pos_of_nonneg_global hμ hk hbot_k (fun x ↦ hno x (hdom_all x))
    have hHM_k := isRealHastingsMcLeodType_decayingSol_of_global_pos hμ hk hbot_k hpos_k
    have hk_eq := lemma_hm_param_eq hμ hHM_k hHM
      (tendsto_decayingSol_div_genAiryF μ k) (tendsto_decayingSol_div_genAiryF μ kStar)
    exact hk_eq.not_lt hlt

/-- Exact characterization of the finite blow-up set `S₁` for odd `μ`:
`hmBlowUpSet μ = Set.Ioi kStar`. -/
theorem hmBlowUpSet_eq_Ioi {μ : ℕ} (hμ : Odd μ) {kStar : ℝ} (hkStar : 0 < kStar)
    (hHM : IsRealHastingsMcLeodType μ (decayingSol μ kStar)) :
    hmBlowUpSet μ = Set.Ioi kStar := by
  obtain ⟨hbotStar, hposStar, _⟩ := hmCritical_global_pos hμ hHM
  ext k; simp only [mem_hmBlowUpSet_iff, Set.mem_Ioi]; constructor
  · rintro ⟨hk, ⟨x_s, hsing⟩, _⟩
    rcases lt_trichotomy k kStar with hlt | rfl | hgt
    · obtain ⟨hbot_k, _⟩ := abs_decayingSol_lt_of_lt_global_pos hμ hk hlt hbotStar hposStar
      rw [hbot_k] at hsing
      exact absurd hsing (EReal.bot_ne_coe x_s)
    · rw [hbotStar] at hsing
      exact absurd hsing (EReal.bot_ne_coe x_s)
    · exact hgt
  · intro hgt
    have hk : 0 < k := hkStar.trans hgt
    have hgt_dom := decayingSol_gt_of_gt_global_pos hμ hbotStar hposStar hgt
    have hpos_dom : ∀ x ∈ decayingDomain μ k, 0 < decayingSol μ k x :=
      fun x hx ↦ (hposStar x).trans (hgt_dom x hx).1
    refine ⟨hk, ?_, hpos_dom⟩
    have hlt_top := decayingSingPoint_lt_top μ k
    induction hsing : decayingSingPoint μ k using EReal.rec with
    | bot =>
      exfalso
      have hdom_all : ∀ x : ℝ, x ∈ decayingDomain μ k :=
        fun x ↦ (decayingDomain_eq_univ_iff.mpr hsing) ▸ Set.mem_univ x
      have hHM_k := isRealHastingsMcLeodType_decayingSol_of_global_pos hμ hk hsing
        (fun x ↦ hpos_dom x (hdom_all x))
      have hk_eq := lemma_hm_param_eq hμ hHM_k hHM
        (tendsto_decayingSol_div_genAiryF μ k) (tendsto_decayingSol_div_genAiryF μ kStar)
      exact hk_eq.not_gt hgt
    | coe x_s => exact ⟨x_s, rfl⟩
    | top => rw [hsing] at hlt_top; exact absurd hlt_top (lt_irrefl _)

/-- Complete parameter trichotomy around the unique Hastings--McLeod parameter `kStar > 0` for
every odd `μ`:
1. `k = kStar` yields the unique real Hastings--McLeod-type solution, strictly positive, strictly
   decreasing, and extending holomorphically to an open connected complex neighborhood of `ℝ`.
2. `0 < k < kStar` yields a global real solution on `ℝ` satisfying `|y_k(x)| < y_{k*}(x)` for all
   `x` and crossing into `(-∞, 0)` (and `hmNegSet μ = Set.Ioo 0 kStar`).
3. `k > kStar` yields a solution satisfying `y_{k*}(x) < y_k(x)` and `y_k'(x) < 0` on its entire
   domain and blowing up at a finite singularity `x_s : ℝ` (and `hmBlowUpSet μ = Set.Ioi kStar`). -/
theorem hm_parameter_trichotomy {μ : ℕ} (hμ : Odd μ) :
    ∃! kStar : ℝ, 0 < kStar ∧ IsRealHastingsMcLeodType μ (decayingSol μ kStar) ∧
      decayingSingPoint μ kStar = ⊥ ∧
      (∀ x : ℝ, 0 < decayingSol μ kStar x) ∧
      (∀ x : ℝ, deriv (decayingSol μ kStar) x < 0) ∧
      (∃ (U : Set ℂ) (Y : ℂ → ℂ),
        IsOpen U ∧ IsPreconnected U ∧ (∀ x : ℝ, (x : ℂ) ∈ U) ∧
          IsComplexPainleveIIMuOn μ Y U ∧
          ∀ x : ℝ, Y (x : ℂ) = (decayingSol μ kStar x : ℂ)) ∧
      hmNegSet μ = Set.Ioo 0 kStar ∧ hmBlowUpSet μ = Set.Ioi kStar ∧
      (∀ k ∈ Set.Ioo 0 kStar, decayingSingPoint μ k = ⊥ ∧
        (∀ x : ℝ, |decayingSol μ k x| < decayingSol μ kStar x) ∧
        ∃ x : ℝ, decayingSol μ k x < 0) ∧
      (∀ k > kStar, (∃ x_s : ℝ, decayingSingPoint μ k = (x_s : EReal)) ∧
        ∀ x ∈ decayingDomain μ k,
          decayingSol μ kStar x < decayingSol μ k x ∧ deriv (decayingSol μ k) x < 0) := by
  obtain ⟨kStar, ⟨hkStar, hHM⟩, huniq⟩ := existsUnique_hmCriticalParam hμ
  obtain ⟨hbotStar, hposStar, hantiStar⟩ := hmCritical_global_pos hμ hHM
  have hS2 := hmNegSet_eq_Ioo hμ hkStar hHM
  have hS1 := hmBlowUpSet_eq_Ioi hμ hkStar hHM
  refine ⟨kStar, ⟨hkStar, hHM, hbotStar, hposStar, hantiStar,
    exists_holomorphic_extension_of_isRealHastingsMcLeodType hHM, hS2, hS1, ?_, ?_⟩,
    fun k hk ↦ huniq k ⟨hk.1, hk.2.1⟩⟩
  · intro k hk
    obtain ⟨hbot_k, habs⟩ := abs_decayingSol_lt_of_lt_global_pos hμ hk.1 hk.2 hbotStar hposStar
    have hk_S2 : k ∈ hmNegSet μ := hS2 ▸ hk
    obtain ⟨_, x, _, hneg⟩ := (mem_hmNegSet_iff μ k).mp hk_S2
    exact ⟨hbot_k, habs, x, hneg⟩
  · intro k hk
    have hk_S1 : k ∈ hmBlowUpSet μ := hS1 ▸ hk
    obtain ⟨_, hsing, _⟩ := (mem_hmBlowUpSet_iff μ k).mp hk_S1
    exact ⟨hsing, decayingSol_gt_of_gt_global_pos hμ hbotStar hposStar hk⟩

/-! ### 2. Supercritical Non-Convexity at `μ = 1` -/

private lemma realNegAxisTerm_one_one : realNegAxisTerm 1 1 = -(1 / (8 * Real.sqrt 2)) := by
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [realNegAxisTerm_apply, painleveFormalCoeff_apply, boutrouxCoeff_one, boutrouxCoeff_zero]
  simp only [Nat.cast_one, mul_one, pow_one]
  have hnum : ((((1 : ℂ) + 2) / 2) ^ 2 * (-(Complex.I / ↑(Real.sqrt 2)) *
      (1 * (1 - 2) / (2 * (1 + 2) ^ 2))) * -Complex.I) =
      (((1 / (8 * Real.sqrt 2) : ℝ) : ℂ)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hsq]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  rw [hnum, Complex.ofReal_re]; ring

/-- **Supercritical non-convexity at `μ = 1`**: for the classical `μ = 1` equation
`y'' = 2 y³ + x y` and its unique Hastings--McLeod parameter `kStar > 0`, every supercritical
solution `y_k` with `k` sufficiently close to `kStar` (`kStar < k < kStar + δ`) is strictly
concave (`y_k''(x₀) < 0`) at some point `x₀ ∈ decayingDomain 1 k`, so supercritical solutions are
not convex on their entire domain at `μ = 1`. -/
theorem exists_supercritical_not_convex_mu_one {kStar : ℝ}
    (hHM : IsRealHastingsMcLeodType 1 (decayingSol 1 kStar)) :
    ∃ δ > (0 : ℝ), ∀ k ∈ Set.Ioo kStar (kStar + δ),
      ∃ x₀ ∈ decayingDomain 1 k, deriv (deriv (decayingSol 1 k)) x₀ < 0 := by
  have hodd1 : Odd (1 : ℕ) := ⟨0, by norm_num⟩
  obtain ⟨hbotStar, hposStar, _⟩ := hmCritical_global_pos hodd1 hHM
  have hexp2 := ((isHastingsMcLeodType_iff 1 _).mp
    ((isRealHastingsMcLeodType_iff 1 _).mp hHM)).2.1 2
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff] at hexp2
  obtain ⟨C, hC⟩ := hexp2
  let yStar := decayingSol 1 kStar
  have hev_neg : ∀ᶠ x in Filter.atBot,
      2 * yStar x ^ 2 + x < 0 := by
    have hrem : ∀ᶠ x in Filter.atBot,
        |yStar x - ((1 / Real.sqrt 2) * (-x) ^ ((1 : ℝ) / 2) -
          (1 / (8 * Real.sqrt 2)) * (-x) ^ (-(5 : ℝ) / 2))| ≤
          max C 0 * (-x) ^ (-(11 : ℝ) / 2) := by
      filter_upwards [hC, eventually_lt_atBot (0 : ℝ)] with x hx hx0
      have hnx : 0 < -x := neg_pos.mpr hx0
      have hsum : ∑ n ∈ Finset.range 2, negAxisScale 1 n x • painleveFormalCoeff 1 n =
          (((1 / Real.sqrt 2) * (-x) ^ ((1 : ℝ) / 2) -
            (1 / (8 * Real.sqrt 2)) * (-x) ^ (-(5 : ℝ) / 2) : ℝ) : ℂ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [smul_eq_mul]
        rw [mul_comm (negAxisScale 1 0 x), mul_comm (negAxisScale 1 1 x),
          painleveFormalCoeff_mul_negAxisScale_of_odd hodd1 0 hx0,
          painleveFormalCoeff_mul_negAxisScale_of_odd hodd1 1 hx0,
          realNegAxisTerm_zero, realNegAxisTerm_one_one]
        push_cast; norm_num; ring
      have hnorm_scale : ‖negAxisScale 1 2 x‖ = (-x) ^ (-(11 : ℝ) / 2) := by
        rw [negAxisScale_apply, negAxisSqrtXMu_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hodd1 h),
          norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg hx0, ← Real.rpow_natCast, ← Real.rpow_sub hnx]
        congr 1; norm_num
      rw [hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hnorm_scale] at hx
      exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hnx.le _))
    let M : ℝ := max C 0
    have hM0 : 0 ≤ M := le_max_right C 0
    have hlim_zero : Tendsto (fun x : ℝ ↦
        (1 / 32 + 2 * Real.sqrt 2 * M + 2 * M ^ 2) * (-x) ^ (-(3 : ℝ))) Filter.atBot (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
          tendsto_neg_atBot_atTop).const_mul (1 / 32 + 2 * Real.sqrt 2 * M + 2 * M ^ 2)
    filter_upwards [hrem, eventually_le_atBot (-1 : ℝ),
      hlim_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hrx hx1 hsmall
    have hnx : 1 ≤ -x := by linarith
    have hnx_pos : 0 < -x := by linarith
    set s : ℝ := -x
    set a : ℝ := (1 / Real.sqrt 2) * s ^ ((1 : ℝ) / 2)
    set b : ℝ := -(1 / (8 * Real.sqrt 2)) * s ^ (-(5 : ℝ) / 2)
    set r : ℝ := yStar x - (a + b)
    have hr_abs : |r| ≤ M * s ^ (-(11 : ℝ) / 2) := by
      simpa only [r, a, b, sub_eq_add_neg, neg_mul, M, s] using hrx
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have ha_sq : 2 * a ^ 2 = s := by
      dsimp only [a]; rw [mul_pow, div_pow, one_pow, hsq2, ← Real.rpow_natCast (s ^ _),
        ← Real.rpow_mul hnx_pos.le]; norm_num; ring
    have hab : 4 * a * b = -(1 / 4) * s ^ (-(2 : ℝ)) := by
      dsimp only [a, b]
      have hp : s ^ ((1 : ℝ) / 2) * s ^ (-(5 : ℝ) / 2) = s ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hnx_pos]; norm_num
      calc 4 * ((1 / Real.sqrt 2) * s ^ ((1 : ℝ) / 2)) *
            (-(1 / (8 * Real.sqrt 2)) * s ^ (-(5 : ℝ) / 2))
          = -(4 / (8 * Real.sqrt 2 ^ 2)) * (s ^ ((1 : ℝ) / 2) * s ^ (-(5 : ℝ) / 2)) := by ring
        _ = -(1 / 4) * s ^ (-(2 : ℝ)) := by rw [hsq2, hp]; norm_num
    have hb_sq : 2 * b ^ 2 = (1 / 64) * s ^ (-(5 : ℝ)) := by
      dsimp only [b]
      have hp : (s ^ (-(5 : ℝ) / 2)) ^ 2 = s ^ (-(5 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnx_pos.le]; norm_num
      calc 2 * (-(1 / (8 * Real.sqrt 2)) * s ^ (-(5 : ℝ) / 2)) ^ 2
          = (2 / (64 * Real.sqrt 2 ^ 2)) * (s ^ (-(5 : ℝ) / 2)) ^ 2 := by ring
        _ = (1 / 64) * s ^ (-(5 : ℝ)) := by rw [hsq2, hp]; norm_num
    have hab_le : |a + b| ≤ (1 / Real.sqrt 2) * s ^ ((1 : ℝ) / 2) := by
      have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hb_le0 : b ≤ 0 := by
        dsimp [b]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
          (Real.rpow_nonneg hnx_pos.le _)
      have hba : 0 ≤ a + b := by
        dsimp only [a, b]
        have hs_le : s ^ (-(5 : ℝ) / 2) ≤ s ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hnx (by norm_num)
        have h18 : 1 / (8 * Real.sqrt 2) ≤ 1 / Real.sqrt 2 := by
          rw [div_le_div_iff₀ (by positivity) hsq_pos]; linarith
        have hmul := mul_le_mul h18 hs_le (Real.rpow_nonneg hnx_pos.le _) (by positivity)
        linarith
      rw [abs_of_nonneg hba]; linarith
    have h4abr : 4 * (a + b) * r ≤ 2 * Real.sqrt 2 * M * s ^ (-(5 : ℝ)) := by
      have h1 := le_abs_self (4 * (a + b) * r)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      have h2 := mul_le_mul hab_le hr_abs (abs_nonneg r) (by positivity)
      have h3 : 4 * ((1 / Real.sqrt 2) * s ^ ((1 : ℝ) / 2) * (M * s ^ (-(11 : ℝ) / 2))) =
          2 * Real.sqrt 2 * M * s ^ (-(5 : ℝ)) := by
        have hp : s ^ ((1 : ℝ) / 2) * s ^ (-(11 : ℝ) / 2) = s ^ (-(5 : ℝ)) := by
          rw [← Real.rpow_add hnx_pos]; norm_num
        have hc : 4 * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; linarith [hsq2]
        calc 4 * ((1 / Real.sqrt 2) * s ^ ((1 : ℝ) / 2) * (M * s ^ (-(11 : ℝ) / 2)))
            = (4 * (1 / Real.sqrt 2)) * M * (s ^ ((1 : ℝ) / 2) * s ^ (-(11 : ℝ) / 2)) := by ring
          _ = 2 * Real.sqrt 2 * M * s ^ (-(5 : ℝ)) := by rw [hc, hp]
      linarith
    have h2r2 : 2 * r ^ 2 ≤ 2 * M ^ 2 * s ^ (-(5 : ℝ)) := by
      have hsq_r : r ^ 2 ≤ (M * s ^ (-(11 : ℝ) / 2)) ^ 2 := by
        rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hr_abs 2
      have hp : (s ^ (-(11 : ℝ) / 2)) ^ 2 = s ^ (-(11 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnx_pos.le]; norm_num
      have hle5 : s ^ (-(11 : ℝ)) ≤ s ^ (-(5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hnx (by norm_num)
      calc 2 * r ^ 2 ≤ 2 * (M * s ^ (-(11 : ℝ) / 2)) ^ 2 := by linarith
        _ = 2 * M ^ 2 * s ^ (-(11 : ℝ)) := by rw [mul_pow, hp]; ring
        _ ≤ 2 * M ^ 2 * s ^ (-(5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle5 (by positivity)
    have hexpand : 2 * yStar x ^ 2 + x =
        -(1 / 4) * s ^ (-(2 : ℝ)) + 2 * b ^ 2 + 4 * (a + b) * r + 2 * r ^ 2 := by
      have hy_eq : yStar x = a + b + r := by dsimp [r]; ring
      have hx_eq : x = -s := by dsimp [s]; ring
      rw [hy_eq, hx_eq]
      linear_combination ha_sq + hab
    have hcomb : 2 * yStar x ^ 2 + x ≤
        s ^ (-(2 : ℝ)) *
          (-(1 / 4) + (1 / 32 + 2 * Real.sqrt 2 * M + 2 * M ^ 2) * s ^ (-(3 : ℝ))) := by
      have hsp : s ^ (-(2 : ℝ)) * s ^ (-(3 : ℝ)) = s ^ (-(5 : ℝ)) := by
        rw [← Real.rpow_add hnx_pos]; norm_num
      have h_rhs : s ^ (-(2 : ℝ)) *
          (-(1 / 4) + (1 / 32 + 2 * Real.sqrt 2 * M + 2 * M ^ 2) * s ^ (-(3 : ℝ))) =
          -(1 / 4) * s ^ (-(2 : ℝ)) + (1 / 32) * s ^ (-(5 : ℝ)) +
            2 * Real.sqrt 2 * M * s ^ (-(5 : ℝ)) + 2 * M ^ 2 * s ^ (-(5 : ℝ)) := by
        linear_combination (1 / 32 + 2 * Real.sqrt 2 * M + 2 * M ^ 2) * hsp
      rw [hexpand, h_rhs, hb_sq]
      have hs5_pos : 0 < s ^ (-(5 : ℝ)) := Real.rpow_pos_of_pos hnx_pos _
      linarith
    exact lt_of_le_of_lt hcomb
      (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hnx_pos _) (by dsimp [s]; linarith [hsmall]))
  obtain ⟨x₀, hx₀_neg⟩ := hev_neg.exists
  have hx₀_dom : x₀ ∈ decayingDomain 1 kStar :=
    (decayingDomain_eq_univ_iff.mpr hbotStar) ▸ Set.mem_univ x₀
  have hcont_fn : ContinuousAt (fun k : ℝ ↦ 2 * decayingSol 1 k x₀ ^ 2 + x₀) kStar :=
    ((continuousAt_decayingSol 1 hx₀_dom).pow 2).const_mul 2 |>.add continuousAt_const
  obtain ⟨δ₁, hδ₁_pos, hδ₁_dom⟩ :=
    exists_Icc_subset_decayingDomain_of_near 1 kStar le_rfl (by simpa using hx₀_dom)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_neg⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcont_fn.tendsto (-(2 * yStar x₀ ^ 2 + x₀) / 2) (by linarith))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun k hk ↦ ?_⟩
  have hdist : dist k kStar < min δ₁ δ₂ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk.1)]; linarith [hk.2]
  have hx₀_dom_k : x₀ ∈ decayingDomain 1 k :=
    hδ₁_dom k (by rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist (min_le_left _ _))
      ⟨le_rfl, le_rfl⟩
  have hneg_k : 2 * decayingSol 1 k x₀ ^ 2 + x₀ < 0 := by
    have h2 : dist (2 * decayingSol 1 k x₀ ^ 2 + x₀) (2 * decayingSol 1 kStar x₀ ^ 2 + x₀) <
        -(2 * yStar x₀ ^ 2 + x₀) / 2 :=
      hδ₂_neg (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_right _ _)))
    rw [Real.dist_eq] at h2
    have hlt := (abs_lt.mp h2).2
    dsimp only [yStar] at hlt hx₀_neg; linarith
  have hpos_k : 0 < decayingSol 1 k x₀ :=
    (hposStar x₀).trans
      (decayingSol_gt_of_gt_global_pos hodd1 hbotStar hposStar hk.1 x₀ hx₀_dom_k).1
  refine ⟨x₀, hx₀_dom_k, ?_⟩
  have hode := ((isRealPainleveIIMuOn_iff 1 _ _).mp (isRealPainleveIIMuOn_decayingSol 1 k)).2.2
    x₀ hx₀_dom_k
  rw [hode, pow_one,
    show 2 * decayingSol 1 k x₀ ^ 3 + x₀ * decayingSol 1 k x₀ =
      decayingSol 1 k x₀ * (2 * decayingSol 1 k x₀ ^ 2 + x₀) by ring]
  exact mul_neg_of_pos_of_neg hpos_k hneg_k

/-! ### 3. Concrete Intended-Domain Non-Vacuity Checks -/

/-- Non-vacuity check at `μ = 3` (first odd `μ > 1`): there exists a unique real
Hastings--McLeod-type solution (strictly positive, strictly decreasing, and extending
holomorphically to an open connected neighborhood of `ℝ`), together with a unique tritronquée
germ on `|\arg x| < 2π / 5`. -/
theorem nonvacuity_odd_mu_three :
    (∃! y : ℝ → ℝ, IsRealHastingsMcLeodType 3 y) ∧
    (∃ y : ℝ → ℝ, IsRealHastingsMcLeodType 3 y ∧ (∀ x : ℝ, 0 < y x) ∧ (∀ x : ℝ, deriv y x < 0) ∧
      ∃ (U : Set ℂ) (Y : ℂ → ℂ),
        IsOpen U ∧ IsPreconnected U ∧ (∀ x : ℝ, (x : ℂ) ∈ U) ∧
          IsComplexPainleveIIMuOn 3 Y U ∧ ∀ x : ℝ, Y (x : ℂ) = (y x : ℂ)) ∧
    (∃! g : Filter.Germ (tritronqueeFilter 3) ℂ, IsTritronqueeGerm 3 g) := by
  have hodd3 : Odd (3 : ℕ) := ⟨1, by norm_num⟩
  obtain ⟨huniq, hprop⟩ := (theorem_hm_main 3).1 hodd3
  rcases huniq with ⟨y, hy, hyu⟩
  exact ⟨⟨y, hy, hyu⟩, ⟨y, hy, (hprop y hy).1, (hprop y hy).2,
    exists_holomorphic_extension_of_isRealHastingsMcLeodType hy⟩,
    existsUnique_tritronquee_germ (by norm_num : 1 ≤ 3)⟩

/-- Non-vacuity check at `μ = 2` (first even `μ > 1`): no Hastings--McLeod-type solution exists,
every positive decaying solution `y_k` blows up at a finite point, and a unique tritronquée germ
exists on `|\arg x| < π / 2`. -/
theorem nonvacuity_even_mu_two :
    (¬ ∃ y : ℝ → ℂ, IsHastingsMcLeodType 2 y) ∧
    (∀ k > (0 : ℝ), (∃ x_s : ℝ, decayingSingPoint 2 k = (x_s : EReal)) ∧
      ∀ x ∈ decayingDomain 2 k, 0 < decayingSol 2 k x) ∧
    (∃! g : Filter.Germ (tritronqueeFilter 2) ℂ, IsTritronqueeGerm 2 g) := by
  have heven2 : Even (2 : ℕ) := ⟨1, by norm_num⟩
  refine ⟨(theorem_hm_main_complex 2).2 heven2, fun k hk ↦ ?_,
    existsUnique_tritronquee_germ (by norm_num : 1 ≤ 2)⟩
  have h := even_mu_decayingSol_pos_and_singular heven2 hk
  exact ⟨h.2, fun x hx ↦ (h.1 x hx).1⟩

/-- Non-vacuity check at `μ = 1` (classical `P_II`): there exists a unique real Hastings--McLeod
solution and a unique tritronquée germ on `|\arg x| < 2π / 3`. -/
theorem nonvacuity_classical_mu_one :
    (∃! y : ℝ → ℝ, IsRealHastingsMcLeodType 1 y) ∧
    (∃! g : Filter.Germ (tritronqueeFilter 1) ℂ, IsTritronqueeGerm 1 g) :=
  ⟨existsUnique_isRealHastingsMcLeodType_of_odd ⟨0, by norm_num⟩,
    existsUnique_tritronquee_germ le_rfl⟩

/-- Non-vacuity check for the Appendix A coupled electro-diffusion ODE system: the explicit
solution `c_+(x) = c_-(x) = x²`, `E(x) = 0`, `A_±(x) = 2 x`, `λ = 1` satisfies
`IsElectroDiffusionSystem` and yields the reduced second-order ODE with zero integration
constant. -/
theorem nonvacuity_electroDiffusion :
    IsElectroDiffusionSystem 1 (fun x ↦ 0 + 2 * x) (fun x ↦ 0 + 2 * x)
      (fun x ↦ x ^ 2) (fun x ↦ x ^ 2) (fun _ ↦ 0) ∧
    ∀ x : ℝ, (1 : ℝ) ^ 2 * deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) x =
      (1 : ℝ) ^ 2 / 2 * (0 : ℝ) ^ 3 + (2 * x ^ 2 + 2 * 0 * x) * (0 : ℝ) := by
  have hsys : IsElectroDiffusionSystem 1 (fun x ↦ 0 + 2 * x) (fun x ↦ 0 + 2 * x)
      (fun x ↦ x ^ 2) (fun x ↦ x ^ 2) (fun _ ↦ 0) := by
    rw [isElectroDiffusionSystem_iff]
    refine ⟨differentiable_pow 2, differentiable_pow 2, contDiff_const, ?_, ?_, ?_⟩
    · intro x
      have hd : deriv (fun t : ℝ ↦ t ^ 2) x = 2 * x := by
        rw [(hasDerivAt_pow 2 x).deriv]; simp
      rw [hd]; ring
    · intro x
      have hd : deriv (fun t : ℝ ↦ t ^ 2) x = 2 * x := by
        rw [(hasDerivAt_pow 2 x).deriv]; simp
      rw [hd]; ring
    · intro x
      simp [deriv_const]
  exact ⟨hsys, electroDiffusion_second_order_ode_zero_const hsys (by norm_num)⟩

end Papers.arxiv_2209_01523

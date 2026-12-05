module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of random assignment process", arXiv:2201.11390, https://arxiv.org/abs/2201.11390.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2201_11390.DistributionTails
public import Papers.arxiv_2201_11390.Greedy
public import Papers.arxiv_2201_11390.IIDMax
public import Papers.arxiv_2201_11390.TailQuantile
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Analysis.Asymptotics.KaramataInverse
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Asymptotics of Random Assignment Maxima and Examples

This module completes the formalization of Mikhail Lifshits and Arman Tadevosian's
*"On the maximum of random assignment process"* (`arXiv:2201.11390`), proving the asymptotic bounds
for the expected random assignment maximum $\mathbb{E}[\mathcal{M}_n]$, the main theorem
(Theorem 1, ), the Section 4 examples table across five standard
distributions, and non-vacuity and hypothesis-sharpness witnesses:

1. **Asymptotic bounds for $\mathbb{E}[\mathcal{M}_n]$ (`\eqref{MM1}`, `\eqref{MM2}`)**:
   eventual upper and lower bounds $(1 - \varepsilon)\,n\,g(1/n) \le \mathbb{E}[\mathcal{M}_n] \le
   (1 + \varepsilon)\,n\,g(1/n)$ using Karamata's Uniform Convergence Theorem at $0^+$ for
   $g(\lfloor \delta n \rfloor^{-1}) / g(n^{-1}) \to 1$, yielding
   $\mathbb{E}[\mathcal{M}_n] \sim n\,g(1/n)$.
2. **Main theorem**: joint asymptotic equivalences
   $\mathbb{E}[M_n] \sim g(1/n)$ and $\mathbb{E}[\mathcal{M}_n] \sim n\,g(1/n)$ in
   `main_asymptotics`, its shifted-index corollary `main_asymptotics_succ`, and the arbitrary
   ensemble version `main_asymptotics_ensemble`.
3. **Section 4 table of standard distributions**: explicit asymptotics for $\mathbb{E}[M_n]$ and
   $\mathbb{E}[\mathcal{M}_n]$ for $\mathcal{N}(0, 1)$, $\mathrm{Exp}(1)$, $\mathrm{Gumbel}(0, 1)$,
   $\mathrm{Laplace}(0, 1)$, and $\mathrm{Poisson}(\lambda)$ ($\lambda > 0$).
4. **Non-vacuity and hypothesis-sharpness witnesses**: joint inhabitation witness
   `exists_main_asymptotics_witness`, bounded-law non-divergence witness
   `not_tendsto_tailQuantile_dirac_zero`, and Pareto(2) heavy-tailed non-slow-variation witness
   `not_isSlowlyVaryingAtZero_paretoTwo`.

## Main declarations

- `Papers.arxiv_2201_11390.eventually_expectedAssignmentMax_le_mul_tailQuantile`,
  `Papers.arxiv_2201_11390.tendsto_tailQuantile_floor_inv_div`,
  `Papers.arxiv_2201_11390.eventually_mul_tailQuantile_le_expectedAssignmentMax`,
  `Papers.arxiv_2201_11390.tendsto_expectedAssignmentMax_div_mul_tailQuantile`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedAssignmentMax_mul_tailQuantile`.
- `Papers.arxiv_2201_11390.main_asymptotics`,
  `Papers.arxiv_2201_11390.main_asymptotics_succ`,
  `Papers.arxiv_2201_11390.main_asymptotics_ensemble`.
- `Papers.arxiv_2201_11390.isEquivalent_expectedIIDMax_gaussianReal_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedAssignmentMax_gaussianReal_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedIIDMax_expMeasure_one`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedAssignmentMax_expMeasure_one`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedIIDMax_gumbelMeasure_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedAssignmentMax_gumbelMeasure_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedIIDMax_laplaceMeasure_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedAssignmentMax_laplaceMeasure_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedIIDMax_poissonMeasure`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedAssignmentMax_poissonMeasure`.
- `Papers.arxiv_2201_11390.exists_main_asymptotics_witness`,
  `Papers.arxiv_2201_11390.not_tendsto_tailQuantile_dirac_zero`,
  `Papers.arxiv_2201_11390.not_isSlowlyVaryingAtZero_paretoTwo`.

## Source correspondence

Corresponds to Theorem 1 (, `\eqref{e11}`, `\eqref{e12}`), the
asymptotic steps `\eqref{MM1}` and `\eqref{MM2}` of Section 3, and the table of
examples in Section 4 of Mikhail Lifshits and Arman Tadevosian,
*"On the maximum of random assignment process"* (`arXiv:2201.11390`).

## Formalization Notes

None. (See `Papers/arxiv_2201_11390/Greedy.lean` and `README.md#formalization-notes` for the
missing floor brackets on $\delta n$ in the Section 3 display on line 384 of
`main.tex`.)
-/

@[expose] public section

namespace Papers.arxiv_2201_11390

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal ProbabilityTheory Topology

private lemma tendsto_inv_natCast_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      eventually_atTop.mpr ⟨1, fun _ hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)⟩⟩

private lemma tendsto_nat_floor_mul_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ Nat.floor (δ * (n : ℝ))) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M ↦ ⟨⌈(M : ℝ) / δ⌉₊, fun n hn ↦ ?_⟩
  refine Nat.le_floor ?_
  have hM : (M : ℝ) / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hmul := (div_le_iff₀ hδ).mp hM
  linarith

/-! ### 1. Asymptotic bounds for `expectedAssignmentMax` -/

/-- Asymptotic upper bound for the expected random assignment maximum: for every $\varepsilon > 0$,
we eventually have $\mathbb{E}[\mathcal{M}_n] \le (1 + \varepsilon)\,n\,g(1/n)$. -/
theorem eventually_expectedAssignmentMax_le_mul_tailQuantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      expectedAssignmentMax μ n ≤ (1 + ε) * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) := by
  filter_upwards [eventually_ne_atTop 0,
    eventually_expectedIIDMax_le_mul_tailQuantile μ hint htop hsv hε] with n hn hhi
  let _ : NeZero n := ⟨hn⟩
  calc
    expectedAssignmentMax μ n
        ≤ (n : ℝ) * expectedIIDMax μ n := expectedAssignmentMax_le_mul_expectedIIDMax μ hint
    _ ≤ (n : ℝ) * ((1 + ε) * tailQuantile μ (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg n)
    _ = (1 + ε) * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) := by ring

/-- Uniform slow-variation ratio limit along $\lfloor \delta n \rfloor$: if `tailQuantile μ` is
slowly varying at $0^+$, then `tailQuantile μ (⌊δ * n⌋₊)⁻¹ / tailQuantile μ n⁻¹ → 1` as
$n \to \infty$ for every $\delta > 0$. -/
theorem tendsto_tailQuantile_floor_inv_div (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ tailQuantile μ (Nat.floor (δ * n) : ℝ)⁻¹ / tailQuantile μ (n : ℝ)⁻¹)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hsv.tendstoUniformlyOn_div (measurable_tailQuantile μ)
      (a := (2 * δ)⁻¹) (b := 2 * δ⁻¹) (by positivity))
    ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (max 1 ⌈2 / δ⌉₊)).and (tendsto_inv_natCast_nhdsGT_zero.eventually hunif)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_ge, huc⟩ := hN n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ceil : 2 / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn_ge)
  have h2_le : 2 ≤ δ * (n : ℝ) := by
    have := (div_le_iff₀ hδ).mp hn_ceil
    linarith
  have hsub_lt : δ * (n : ℝ) - 1 < (Nat.floor (δ * (n : ℝ)) : ℝ) := Nat.sub_one_lt_floor _
  have hhalf_lt : (1 / 2) * (δ * (n : ℝ)) < (Nat.floor (δ * (n : ℝ)) : ℝ) := by linarith
  have hfloor_le : (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ δ * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hfloor_pos : (0 : ℝ) < (Nat.floor (δ * (n : ℝ)) : ℝ) :=
    lt_trans (by positivity) hhalf_lt
  let c : ℝ := (n : ℝ) / (Nat.floor (δ * (n : ℝ)) : ℝ)
  have hc_lo : (2 * δ)⁻¹ ≤ c := by
    have h1 : (2 * δ)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith)
    have h2 : δ⁻¹ = (n : ℝ) / (δ * (n : ℝ)) := by field_simp [hn_pos.ne', hδ.ne']
    have h3 : (n : ℝ) / (δ * (n : ℝ)) ≤ c :=
      div_le_div_of_nonneg_left hn_pos.le hfloor_pos hfloor_le
    exact h1.trans (h2.trans_le h3)
  have hc_hi : c ≤ 2 * δ⁻¹ := by
    have h1 : c ≤ (n : ℝ) / ((1 / 2) * (δ * (n : ℝ))) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) hhalf_lt.le
    have h2 : (n : ℝ) / ((1 / 2) * (δ * (n : ℝ))) = 2 * δ⁻¹ := by
      field_simp [hn_pos.ne', hδ.ne']
    exact h1.trans_eq h2
  have hc_mul : c * (n : ℝ)⁻¹ = (Nat.floor (δ * (n : ℝ)) : ℝ)⁻¹ := by
    dsimp only [c]
    field_simp [hn_pos.ne', hfloor_pos.ne']
  have hd := huc c ⟨hc_lo, hc_hi⟩
  rw [dist_comm, hc_mul] at hd
  exact hd

/-- Asymptotic lower bound for the expected random assignment maximum: for every $\varepsilon > 0$,
we eventually have $(1 - \varepsilon)\,n\,g(1/n) \le \mathbb{E}[\mathcal{M}_n]$. -/
theorem eventually_mul_tailQuantile_le_expectedAssignmentMax (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) ≤ expectedAssignmentMax μ n := by
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_one : δ < 1 := hδ_half.trans_lt (by norm_num)
  have h4δ_le : 4 * δ ≤ ε := by
    have : δ ≤ ε / 4 := min_le_left _ _
    linarith
  let C₁ : ℝ := |expectedIIDMax μ 1|
  have hfloor_top : Tendsto (fun n : ℕ ↦ Nat.floor (δ * (n : ℝ))) atTop atTop :=
    tendsto_nat_floor_mul_atTop hδ_pos
  have hQ_top : Tendsto (fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) atTop atTop :=
    tendsto_tailQuantile_inv_atTop μ htop
  have hM_floor :
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero (Nat.floor (δ * (n : ℝ)))],
        (1 - δ) * tailQuantile μ (Nat.floor (δ * n) : ℝ)⁻¹ ≤
          expectedIIDMax μ (Nat.floor (δ * n)) :=
    hfloor_top.eventually (eventually_mul_tailQuantile_le_expectedIIDMax μ hint htop hsv hδ_pos)
  have hR_ratio := tendsto_tailQuantile_floor_inv_div μ hsv hδ_pos
  filter_upwards [eventually_ge_atTop (max 1 ⌈δ⁻¹⌉₊),
    hfloor_top.eventually_ge_atTop 1,
    hQ_top.eventually_gt_atTop 0,
    hQ_top.eventually_ge_atTop (C₁ / δ),
    hM_floor,
    hR_ratio.eventually (eventually_gt_nhds (by linarith : 1 - δ < 1))] with
      n hn_ge hk1 hQn_pos hQn_C hM_low hratio
  let k : ℕ := Nat.floor (δ * (n : ℝ))
  have hk0 : k ≠ 0 := by omega
  let _inst : NeZero k := ⟨hk0⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_le_mul : (k : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_le_n : k ≤ n := by
    have hmul_lt : δ * (n : ℝ) < (n : ℝ) := mul_lt_of_lt_one_left hn_pos hδ_lt_one
    exact_mod_cast (hk_le_mul.trans_lt hmul_lt).le
  have hsplit := repaired_split_lower_bound μ hint (δ := δ) hk1 hk_le_n
  dsimp only at hsplit
  have hQk_ge : (1 - δ) * tailQuantile μ (n : ℝ)⁻¹ ≤ tailQuantile μ (k : ℝ)⁻¹ :=
    ((lt_div_iff₀ hQn_pos).mp hratio).le
  have hMk_ge : (1 - δ) * ((1 - δ) * tailQuantile μ (n : ℝ)⁻¹) ≤ expectedIIDMax μ k :=
    (mul_le_mul_of_nonneg_left hQk_ge (by linarith)).trans (hM_low)
  have hnk_ge : (1 - δ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_le_n]
    linarith
  have hmain_term :
      (1 - δ) ^ 3 * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) ≤
        ((n - k : ℕ) : ℝ) * expectedIIDMax μ k := by
    have hprod_nonneg : 0 ≤ (1 - δ) * ((1 - δ) * tailQuantile μ (n : ℝ)⁻¹) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hQn_pos.le)
    calc
      (1 - δ) ^ 3 * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹)
          = ((1 - δ) * (n : ℝ)) * ((1 - δ) * ((1 - δ) * tailQuantile μ (n : ℝ)⁻¹)) := by ring
      _ ≤ ((n - k : ℕ) : ℝ) * expectedIIDMax μ k :=
          mul_le_mul hnk_ge hMk_ge hprod_nonneg (Nat.cast_nonneg _)
  have hC₁_le : C₁ ≤ δ * tailQuantile μ (n : ℝ)⁻¹ := by
    have h := (div_le_iff₀ hδ_pos).mp hQn_C
    linarith
  have hk_le_nR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
  have hrem_term :
      -δ * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) ≤ (k : ℝ) * expectedIIDMax μ 1 := by
    have hneg_abs : -C₁ ≤ expectedIIDMax μ 1 := neg_abs_le _
    calc
      -δ * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹)
          = (n : ℝ) * (-(δ * tailQuantile μ (n : ℝ)⁻¹)) := by ring
      _ ≤ (n : ℝ) * (-C₁) :=
          mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
      _ ≤ (k : ℝ) * (-C₁) :=
          mul_le_mul_of_nonpos_right hk_le_nR (by linarith [abs_nonneg (expectedIIDMax μ 1)])
      _ ≤ (k : ℝ) * expectedIIDMax μ 1 :=
          mul_le_mul_of_nonneg_left hneg_abs (Nat.cast_nonneg k)
  have hpoly : 1 - ε ≤ (1 - δ) ^ 3 - δ := by
    have hcube : (1 - δ) ^ 3 - δ - (1 - 4 * δ) = δ ^ 2 * (3 - δ) := by ring
    have hnn : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg δ) (by linarith)
    linarith
  calc
    (1 - ε) * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹)
        ≤ ((1 - δ) ^ 3 - δ) * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hpoly (mul_nonneg hn_pos.le hQn_pos.le)
    _ = (1 - δ) ^ 3 * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) +
          (-δ * ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹)) := by ring
    _ ≤ ((n - k : ℕ) : ℝ) * expectedIIDMax μ k + (k : ℝ) * expectedIIDMax μ 1 :=
        add_le_add hmain_term hrem_term
    _ ≤ expectedAssignmentMax μ n := hsplit

/-- Ratio convergence of the expected random assignment maximum:
$\mathbb{E}[\mathcal{M}_n] / (n \, g(1/n)) \to 1$ as $n \to \infty$. -/
theorem tendsto_expectedAssignmentMax_div_mul_tailQuantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) :
    Tendsto
      (fun n : ℕ ↦ expectedAssignmentMax μ n / ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop 1).and <|
      (tendsto_tailQuantile_inv_atTop μ htop).eventually_gt_atTop 0 |>.and <|
      (eventually_mul_tailQuantile_le_expectedAssignmentMax μ hint htop hsv (half_pos hε)).and
      (eventually_expectedAssignmentMax_le_mul_tailQuantile μ hint htop hsv (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hQ_pos, hlo, hhi⟩ := hN n hn
  have hden_pos : 0 < (n : ℝ) * tailQuantile μ (n : ℝ)⁻¹ :=
    mul_pos (Nat.cast_pos.mpr hn1) hQ_pos
  rw [Real.dist_eq, abs_lt]
  have hlo' : 1 - ε / 2 ≤ expectedAssignmentMax μ n / ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) :=
    (le_div_iff₀ hden_pos).mpr hlo
  have hhi' : expectedAssignmentMax μ n / ((n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) ≤ 1 + ε / 2 :=
    (div_le_iff₀ hden_pos).mpr hhi
  constructor <;> linarith

/-- Asymptotic equivalence of the expected random assignment maximum:
$\mathbb{E}[\mathcal{M}_n] \sim n \, g(1/n)$ as $n \to \infty$. -/
theorem isEquivalent_expectedAssignmentMax_mul_tailQuantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) :
    (fun n : ℕ ↦ expectedAssignmentMax μ n) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_expectedAssignmentMax_div_mul_tailQuantile μ hint htop hsv)

/-! ### 2. Main theorem and ensemble formulations -/

/-- Main asymptotic theorem for i.i.d. maxima and random assignment maxima: if a real probability
law $\mu$ has finite first moment and its tail quantile function $g = \mathrm{tailQuantile}\,\mu$
tends to $+\infty$ and is slowly varying at $0^+$, then $\mathbb{E}[M_n] \sim g(1/n)$ and
$\mathbb{E}[\mathcal{M}_n] \sim n \, g(1/n)$ as $n \to \infty$. -/
theorem main_asymptotics (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) :
    ((fun n : ℕ ↦
      if hn : n = 0 then 0 else @expectedIIDMax μ n ⟨hn⟩) ~[atTop]
        fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) ∧
      ((fun n : ℕ ↦ expectedAssignmentMax μ n) ~[atTop]
        fun n : ℕ ↦ (n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) :=
  ⟨isEquivalent_expectedIIDMax_tailQuantile μ hint htop hsv,
    isEquivalent_expectedAssignmentMax_mul_tailQuantile μ hint htop hsv⟩

/-- Shifted-index version of the main asymptotic theorem without an `if`-guard at $n = 0$. -/
theorem main_asymptotics_succ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) :
    ((fun n : ℕ ↦ expectedIIDMax μ (n + 1)) ~[atTop]
        fun n : ℕ ↦ tailQuantile μ ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      ((fun n : ℕ ↦ expectedAssignmentMax μ (n + 1)) ~[atTop]
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * tailQuantile μ ((n + 1 : ℕ) : ℝ)⁻¹) :=
  ⟨isEquivalent_expectedIIDMax_succ_tailQuantile μ hint htop hsv,
    (isEquivalent_expectedAssignmentMax_mul_tailQuantile μ hint htop hsv).comp_tendsto
      (tendsto_add_atTop_nat 1)⟩

/-- Arbitrary-space ensemble version of the main asymptotic theorem: for any sequence of i.i.d.
vectors $X_n$ and i.i.d. square matrices $A_n$ with common marginal law $\mu$ satisfying finite
first moment, divergence, and slow variation of `tailQuantile μ` at $0^+$, both
$\mathbb{E}[M_n] \sim g(1/n)$ and $\mathbb{E}[\mathcal{M}_n] \sim n \, g(1/n)$ hold as
$n \to \infty$. -/
theorem main_asymptotics_ensemble {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ))
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    (P₁ : ∀ n, Measure (Ω₁ n)) (P₂ : ∀ n, Measure (Ω₂ n))
    (X : ∀ n, [NeZero n] → Fin n → Ω₁ n → ℝ)
    (hindep₁ : ∀ n [NeZero n], ProbabilityTheory.iIndepFun (X n) (P₁ n))
    (hlaw₁ : ∀ n [NeZero n], ∀ i, ProbabilityTheory.HasLaw (X n i) μ (P₁ n))
    (A : ∀ n, Fin n → Fin n → Ω₂ n → ℝ)
    (hindep₂ : ∀ n, ProbabilityTheory.iIndepFun (Function.uncurry (A n)) (P₂ n))
    (hlaw₂ : ∀ n, ∀ i j, ProbabilityTheory.HasLaw (A n i j) μ (P₂ n)) :
    ((fun n : ℕ ↦
      if hn : n = 0 then 0 else
        ∫ ω, @iidMax n ⟨hn⟩ (Ω₁ n) (@X n ⟨hn⟩) ω ∂(P₁ n)) ~[atTop]
        fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) ∧
      ((fun n : ℕ ↦ ∫ ω, assignmentMax (A n) ω ∂(P₂ n)) ~[atTop]
        fun n : ℕ ↦ (n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) := by
  refine ⟨isEquivalent_integral_iidMax_tailQuantile hint htop hsv P₁ X hindep₁ hlaw₁, ?_⟩
  refine (isEquivalent_expectedAssignmentMax_mul_tailQuantile μ hint htop hsv).congr_left ?_
  exact Eventually.of_forall fun n ↦
    (integral_assignmentMax_eq_expectedAssignmentMax (hindep₂ n) (hlaw₂ n)).symm

/-! ### 3. Section 4 examples table for five standard distributions -/

private lemma tailQuantile_gaussianReal_zero_one_isEquivalent :
    (fun n : ℕ ↦ tailQuantile (ProbabilityTheory.gaussianReal 0 1) (n : ℝ)⁻¹) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * Real.log n) := by
  have h := isEquivalent_tailQuantile_gaussianReal_zero_one.comp_tendsto
    tendsto_inv_natCast_nhdsGT_zero
  simpa only [Function.comp_def, inv_inv] using h

/-- Standard normal $\mathcal{N}(0, 1)$ i.i.d. maximum asymptotics:
$\mathbb{E}[M_n] \sim \sqrt{2 \log n}$ as $n \to \infty$. -/
theorem isEquivalent_expectedIIDMax_gaussianReal_zero_one :
    (fun n : ℕ ↦
      if hn : n = 0 then 0 else @expectedIIDMax (ProbabilityTheory.gaussianReal 0 1) n ⟨hn⟩)
        ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * Real.log n) :=
  (main_asymptotics (ProbabilityTheory.gaussianReal 0 1)
    integrable_id_gaussianReal_zero_one
    tendsto_tailQuantile_gaussianReal_zero_one
    isSlowlyVaryingAtZero_tailQuantile_gaussianReal_zero_one).1.trans
    tailQuantile_gaussianReal_zero_one_isEquivalent

/-- Standard normal $\mathcal{N}(0, 1)$ random assignment maximum asymptotics:
$\mathbb{E}[\mathcal{M}_n] \sim n \sqrt{2 \log n}$ as $n \to \infty$. -/
theorem isEquivalent_expectedAssignmentMax_gaussianReal_zero_one :
    (fun n : ℕ ↦ expectedAssignmentMax (ProbabilityTheory.gaussianReal 0 1) n) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.sqrt (2 * Real.log n) :=
  (main_asymptotics (ProbabilityTheory.gaussianReal 0 1)
    integrable_id_gaussianReal_zero_one
    tendsto_tailQuantile_gaussianReal_zero_one
    isSlowlyVaryingAtZero_tailQuantile_gaussianReal_zero_one).2.trans
    (Asymptotics.IsEquivalent.refl.mul tailQuantile_gaussianReal_zero_one_isEquivalent)

private lemma tailQuantile_expMeasure_one_isEquivalent :
    (fun n : ℕ ↦ tailQuantile (ProbabilityTheory.expMeasure 1) (n : ℝ)⁻¹) ~[atTop]
      fun n : ℕ ↦ Real.log n := by
  have hev : (fun n : ℕ ↦ tailQuantile (ProbabilityTheory.expMeasure 1) (n : ℝ)⁻¹) =ᶠ[atTop]
      fun n : ℕ ↦ Real.log n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp0 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have hp1 : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
    rw [tailQuantile_expMeasure_one ⟨hp0, hp1⟩, Real.log_inv, neg_neg]
  exact hev.isEquivalent

/-- Unit-rate exponential $\mathrm{Exp}(1)$ i.i.d. maximum asymptotics:
$\mathbb{E}[M_n] \sim \log n$ as $n \to \infty$. -/
theorem isEquivalent_expectedIIDMax_expMeasure_one :
    (fun n : ℕ ↦
      if hn : n = 0 then 0 else @expectedIIDMax (ProbabilityTheory.expMeasure 1) n ⟨hn⟩) ~[atTop]
      fun n : ℕ ↦ Real.log n := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  exact (main_asymptotics (ProbabilityTheory.expMeasure 1)
    integrable_id_expMeasure_one
    tendsto_tailQuantile_expMeasure_one
    isSlowlyVaryingAtZero_tailQuantile_expMeasure_one).1.trans
    tailQuantile_expMeasure_one_isEquivalent

/-- Unit-rate exponential $\mathrm{Exp}(1)$ random assignment maximum asymptotics:
$\mathbb{E}[\mathcal{M}_n] \sim n \log n$ as $n \to \infty$. -/
theorem isEquivalent_expectedAssignmentMax_expMeasure_one :
    (fun n : ℕ ↦ expectedAssignmentMax (ProbabilityTheory.expMeasure 1) n) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  exact (main_asymptotics (ProbabilityTheory.expMeasure 1)
    integrable_id_expMeasure_one
    tendsto_tailQuantile_expMeasure_one
    isSlowlyVaryingAtZero_tailQuantile_expMeasure_one).2.trans
    (Asymptotics.IsEquivalent.refl.mul tailQuantile_expMeasure_one_isEquivalent)

private lemma tailQuantile_gumbelMeasure_zero_one_isEquivalent :
    (fun n : ℕ ↦ tailQuantile (TauCeti.Probability.gumbelMeasure 0 1) (n : ℝ)⁻¹) ~[atTop]
      fun n : ℕ ↦ Real.log n := by
  have h := isEquivalent_tailQuantile_gumbelMeasure_zero_one.comp_tendsto
    tendsto_inv_natCast_nhdsGT_zero
  simpa only [Function.comp_def, Real.log_inv, neg_neg] using h

/-- Standard Gumbel $\mathrm{Gumbel}(0, 1)$ i.i.d. maximum asymptotics:
$\mathbb{E}[M_n] \sim \log n$ as $n \to \infty$. -/
theorem isEquivalent_expectedIIDMax_gumbelMeasure_zero_one :
    (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        @expectedIIDMax (TauCeti.Probability.gumbelMeasure 0 1) n ⟨hn⟩) ~[atTop]
      fun n : ℕ ↦ Real.log n := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  exact (main_asymptotics (TauCeti.Probability.gumbelMeasure 0 1)
    integrable_id_gumbelMeasure_zero_one
    tendsto_tailQuantile_gumbelMeasure_zero_one
    isSlowlyVaryingAtZero_tailQuantile_gumbelMeasure_zero_one).1.trans
    tailQuantile_gumbelMeasure_zero_one_isEquivalent

/-- Standard Gumbel $\mathrm{Gumbel}(0, 1)$ random assignment maximum asymptotics:
$\mathbb{E}[\mathcal{M}_n] \sim n \log n$ as $n \to \infty$. -/
theorem isEquivalent_expectedAssignmentMax_gumbelMeasure_zero_one :
    (fun n : ℕ ↦ expectedAssignmentMax (TauCeti.Probability.gumbelMeasure 0 1) n) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  exact (main_asymptotics (TauCeti.Probability.gumbelMeasure 0 1)
    integrable_id_gumbelMeasure_zero_one
    tendsto_tailQuantile_gumbelMeasure_zero_one
    isSlowlyVaryingAtZero_tailQuantile_gumbelMeasure_zero_one).2.trans
    (Asymptotics.IsEquivalent.refl.mul tailQuantile_gumbelMeasure_zero_one_isEquivalent)

private lemma tailQuantile_laplaceMeasure_zero_one_isEquivalent :
    (fun n : ℕ ↦ tailQuantile (TauCeti.Probability.laplaceMeasure 0 1) (n : ℝ)⁻¹) ~[atTop]
      fun n : ℕ ↦ Real.log n := by
  have h := isEquivalent_tailQuantile_laplaceMeasure_zero_one.comp_tendsto
    tendsto_inv_natCast_nhdsGT_zero
  simpa only [Function.comp_def, Real.log_inv, neg_neg] using h

/-- Standard Laplace $\mathrm{Laplace}(0, 1)$ i.i.d. maximum asymptotics:
$\mathbb{E}[M_n] \sim \log n$ as $n \to \infty$. -/
theorem isEquivalent_expectedIIDMax_laplaceMeasure_zero_one :
    (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        @expectedIIDMax (TauCeti.Probability.laplaceMeasure 0 1) n ⟨hn⟩) ~[atTop]
      fun n : ℕ ↦ Real.log n := by
  let _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  exact (main_asymptotics (TauCeti.Probability.laplaceMeasure 0 1)
    integrable_id_laplaceMeasure_zero_one
    tendsto_tailQuantile_laplaceMeasure_zero_one
    isSlowlyVaryingAtZero_tailQuantile_laplaceMeasure_zero_one).1.trans
    tailQuantile_laplaceMeasure_zero_one_isEquivalent

/-- Standard Laplace $\mathrm{Laplace}(0, 1)$ random assignment maximum asymptotics:
$\mathbb{E}[\mathcal{M}_n] \sim n \log n$ as $n \to \infty$. -/
theorem isEquivalent_expectedAssignmentMax_laplaceMeasure_zero_one :
    (fun n : ℕ ↦ expectedAssignmentMax (TauCeti.Probability.laplaceMeasure 0 1) n) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  let _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  exact (main_asymptotics (TauCeti.Probability.laplaceMeasure 0 1)
    integrable_id_laplaceMeasure_zero_one
    tendsto_tailQuantile_laplaceMeasure_zero_one
    isSlowlyVaryingAtZero_tailQuantile_laplaceMeasure_zero_one).2.trans
    (Asymptotics.IsEquivalent.refl.mul tailQuantile_laplaceMeasure_zero_one_isEquivalent)

private lemma tailQuantile_poissonMeasure_isEquivalent {lam : NNReal} (hlam : 0 < lam) :
    (fun n : ℕ ↦ tailQuantile Po(ℝ, lam) (n : ℝ)⁻¹) ~[atTop]
      fun n : ℕ ↦ Real.log n / Real.log (Real.log n) := by
  have h := (isEquivalent_tailQuantile_poissonMeasure hlam).comp_tendsto
    tendsto_inv_natCast_nhdsGT_zero
  simpa only [Function.comp_def, Real.log_inv, neg_neg, inv_inv] using h

/-- Poisson $\mathrm{Poisson}(\lambda)$ ($\lambda > 0$) i.i.d. maximum asymptotics:
$\mathbb{E}[M_n] \sim \log n / \log \log n$ as $n \to \infty$. -/
theorem isEquivalent_expectedIIDMax_poissonMeasure {lam : NNReal} (hlam : 0 < lam) :
    (fun n : ℕ ↦
      if hn : n = 0 then 0 else @expectedIIDMax Po(ℝ, lam) n ⟨hn⟩) ~[atTop]
      fun n : ℕ ↦ Real.log n / Real.log (Real.log n) :=
  (main_asymptotics Po(ℝ, lam)
    (integrable_id_map_cast_poissonMeasure lam)
    (tendsto_tailQuantile_poissonMeasure hlam)
    (isSlowlyVaryingAtZero_tailQuantile_poissonMeasure hlam)).1.trans
    (tailQuantile_poissonMeasure_isEquivalent hlam)

/-- Poisson $\mathrm{Poisson}(\lambda)$ ($\lambda > 0$) random assignment maximum asymptotics:
$\mathbb{E}[\mathcal{M}_n] \sim n \log n / \log \log n$ as $n \to \infty$. -/
theorem isEquivalent_expectedAssignmentMax_poissonMeasure {lam : NNReal} (hlam : 0 < lam) :
    (fun n : ℕ ↦ expectedAssignmentMax Po(ℝ, lam) n) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n / Real.log (Real.log n) := by
  have h := (main_asymptotics Po(ℝ, lam)
    (integrable_id_map_cast_poissonMeasure lam)
    (tendsto_tailQuantile_poissonMeasure hlam)
    (isSlowlyVaryingAtZero_tailQuantile_poissonMeasure hlam)).2.trans
    (Asymptotics.IsEquivalent.refl.mul (tailQuantile_poissonMeasure_isEquivalent hlam))
  exact h.congr_right (Eventually.of_forall fun n ↦ (mul_div_assoc _ _ _).symm)

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

/-- Joint non-vacuity witness for `main_asymptotics`: the unit-rate exponential law
$\mathrm{Exp}(1)$ satisfies all hypotheses and both conclusions with divergent expected maxima. -/
theorem exists_main_asymptotics_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable id μ ∧
      Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop ∧
      Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ) ∧
      Tendsto (fun n : ℕ ↦
        if hn : n = 0 then 0 else @expectedIIDMax μ n ⟨hn⟩) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ expectedAssignmentMax μ n) atTop atTop ∧
      ((fun n : ℕ ↦
        if hn : n = 0 then 0 else @expectedIIDMax μ n ⟨hn⟩) ~[atTop]
          fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) ∧
      ((fun n : ℕ ↦ expectedAssignmentMax μ n) ~[atTop]
        fun n : ℕ ↦ (n : ℝ) * tailQuantile μ (n : ℝ)⁻¹) := by
  let μ : Measure ℝ := ProbabilityTheory.expMeasure 1
  have hprob : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hint : Integrable id μ := integrable_id_expMeasure_one
  have htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_tailQuantile_expMeasure_one
  have hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ) :=
    isSlowlyVaryingAtZero_tailQuantile_expMeasure_one
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hIID_top :
      Tendsto (fun n : ℕ ↦
        if hn : n = 0 then 0 else @expectedIIDMax μ n ⟨hn⟩) atTop atTop :=
    isEquivalent_expectedIIDMax_expMeasure_one.symm.tendsto_atTop hlog
  have hNLog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_right (Nat.cast_nonneg n) hn
  have hAssign_top : Tendsto (fun n : ℕ ↦ expectedAssignmentMax μ n) atTop atTop :=
    isEquivalent_expectedAssignmentMax_expMeasure_one.symm.tendsto_atTop hNLog
  have hmain := main_asymptotics μ hint htop hsv
  exact ⟨μ, hprob, hint, htop, hsv, hIID_top, hAssign_top, hmain.1, hmain.2⟩

/-- Hypothesis-sharpness witness for tail-quantile divergence: the Dirac point mass $\delta_0$ is a
probability law with finite first moment whose tail quantile is identically $0$ on $(0, 1)$, so
`Integrable id μ` alone does not imply `Tendsto (tailQuantile μ) (𝓝[>] 0) atTop`. -/
theorem not_tendsto_tailQuantile_dirac_zero :
    let μ : Measure ℝ := Measure.dirac 0
    IsProbabilityMeasure μ ∧ Integrable id μ ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, tailQuantile μ p = 0) ∧
      ¬ Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop := by
  let μ : Measure ℝ := Measure.dirac 0
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hint : Integrable id μ := integrable_dirac (by simp)
  have hq : ∀ p ∈ Set.Ioo (0 : ℝ) 1, tailQuantile μ p = 0 := by
    intro p hp
    have hset : {r : ℝ | μ.real (Set.Ici r) ≤ p} = Set.Ioi (0 : ℝ) := by
      ext r
      rw [Set.mem_ofPred_eq, Set.mem_Ioi]
      by_cases hr : 0 < r
      · have h0 : μ.real (Set.Ici r) = 0 := by
          dsimp only [μ]
          rw [measureReal_def, Measure.dirac_apply' (0 : ℝ) measurableSet_Ici,
            Set.indicator_of_notMem (not_le.mpr hr), ENNReal.toReal_zero]
        simp [h0, hr, hp.1.le]
      · have h1 : μ.real (Set.Ici r) = 1 := by
          dsimp only [μ]
          rw [measureReal_def, Measure.dirac_apply' (0 : ℝ) measurableSet_Ici,
            Set.indicator_of_mem (not_lt.mp hr), Pi.one_apply, ENNReal.toReal_one]
        simp [h1, hr, hp.2.not_ge]
    have hsInf : sInf (Set.Ioi (0 : ℝ)) = 0 :=
      le_antisymm
        (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ csInf_le ⟨0, fun _ hx ↦ hx.le⟩ hy)
        (le_csInf Set.nonempty_Ioi fun _ hx ↦ hx.le)
    rw [tailQuantile_def, hset, hsInf]
  have hnot : ¬ Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop := by
    intro htop
    obtain ⟨p, hp_mem, hp_ge⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (htop.eventually_ge_atTop (1 : ℝ))).exists
    linarith [hq p hp_mem]
  exact ⟨hprob, hint, hq, hnot⟩

/-- Hypothesis-sharpness witness for slow variation: the Pareto(2) law pushed forward from
$\mathrm{Unif}(0, 1]$ by $u \mapsto (\sqrt{u})^{-1}$ satisfies $\mathbb{E}|X| < \infty$ and
$g(p) = p^{-1/2} \to +\infty$ as $p \to 0^+$, yet $g$ is not slowly varying at $0^+$. -/
theorem not_isSlowlyVaryingAtZero_paretoTwo :
    let μ : Measure ℝ :=
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun u : ℝ ↦ (Real.sqrt u)⁻¹)
    IsProbabilityMeasure μ ∧ Integrable id μ ∧
      Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop ∧
      ¬ Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ) := by
  let f : ℝ → ℝ := fun u ↦ (Real.sqrt u)⁻¹
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let μ : Measure ℝ := ρ.map f
  have hf_meas : Measurable f := Real.continuous_sqrt.measurable.inv
  have hρ_univ : ρ Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  have hρ_prob : IsProbabilityMeasure ρ := ⟨hρ_univ⟩
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, hρ_univ]⟩
  have hint_ρ : Integrable f ρ := by
    have hpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
    refine hpow_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    dsimp only [f]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.1.le]
  have hint_μ : Integrable id μ :=
    (integrable_map_measure aestronglyMeasurable_id hf_meas.aemeasurable).mpr hint_ρ
  have htail : ∀ {r : ℝ}, 1 ≤ r → μ.real (Set.Ici r) = (r ^ 2)⁻¹ := by
    intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hpre : Set.Ioc (0 : ℝ) 1 ∩ f ⁻¹' Set.Ici r = Set.Ioc (0 : ℝ) (r⁻¹ ^ 2) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_preimage, Set.mem_Ici, f]
      constructor
      · rintro ⟨⟨hu0, _⟩, hur⟩
        have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
        have hle_sqrt : Real.sqrt u ≤ r⁻¹ := (le_inv_comm₀ hr_pos hsqrt_pos).mp hur
        have hu_le : u ≤ r⁻¹ ^ 2 := by
          simpa only [Real.sq_sqrt hu0.le] using pow_le_pow_left₀ hsqrt_pos.le hle_sqrt 2
        exact ⟨hu0, hu_le⟩
      · rintro ⟨hu0, hu_sq⟩
        have hsq_le : r⁻¹ ^ 2 ≤ 1 := by
          have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
          nlinarith [inv_nonneg.mpr hr_pos.le]
        have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
        have hle_sqrt : Real.sqrt u ≤ r⁻¹ := by
          calc
            Real.sqrt u ≤ Real.sqrt (r⁻¹ ^ 2) := Real.sqrt_le_sqrt hu_sq
            _ = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr_pos.le)
        exact ⟨⟨hu0, hu_sq.trans hsq_le⟩, (le_inv_comm₀ hsqrt_pos hr_pos).mp hle_sqrt⟩
    rw [map_measureReal_apply hf_meas measurableSet_Ici, measureReal_def]
    dsimp only [ρ]
    rw [Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm, hpre, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal (sq_nonneg r⁻¹), inv_pow]
  have htail_lt : ∀ {r : ℝ}, r < 1 → μ.real (Set.Ici r) = 1 := by
    intro r hr
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ f ⁻¹' Set.Ici r := by
      intro u hu
      have hsqrt_le : Real.sqrt u ≤ 1 := (Real.sqrt_le_one).mpr hu.2
      have h1_le : 1 ≤ (Real.sqrt u)⁻¹ :=
        one_le_inv₀ (Real.sqrt_pos.mpr hu.1) |>.mpr hsqrt_le
      exact hr.le.trans h1_le
    rw [map_measureReal_apply hf_meas measurableSet_Ici, measureReal_def]
    dsimp only [ρ]
    rw [Measure.restrict_apply' measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hq : ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → tailQuantile μ p = (Real.sqrt p)⁻¹ := by
    intro p hp
    have hsqrt_p_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp.1
    have hsqrt_p_lt : Real.sqrt p < 1 := by
      calc
        Real.sqrt p < Real.sqrt 1 := Real.sqrt_lt_sqrt hp.1.le hp.2
        _ = 1 := Real.sqrt_one
    have h1_lt : 1 < (Real.sqrt p)⁻¹ := one_lt_inv₀ hsqrt_p_pos |>.mpr hsqrt_p_lt
    have hset : {r : ℝ | μ.real (Set.Ici r) ≤ p} = Set.Ici (Real.sqrt p)⁻¹ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      by_cases hr : 1 ≤ r
      · rw [htail hr]
        have hr_pos : 0 < r := zero_lt_one.trans_le hr
        constructor
        · intro hinv
          have hp_le_sq : p⁻¹ ≤ r ^ 2 := (inv_le_comm₀ (pow_pos hr_pos 2) hp.1).mp hinv
          have hsqrt_le : Real.sqrt p⁻¹ ≤ r := by
            calc
              Real.sqrt p⁻¹ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hp_le_sq
              _ = r := Real.sqrt_sq hr_pos.le
          rwa [Real.sqrt_inv] at hsqrt_le
        · intro hinv
          rw [← Real.sqrt_inv] at hinv
          have hp_le_sq : p⁻¹ ≤ r ^ 2 := by
            simpa only [Real.sq_sqrt (inv_nonneg.mpr hp.1.le)] using
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hinv 2
          exact (inv_le_comm₀ hp.1 (pow_pos hr_pos 2)).mp hp_le_sq
      · push Not at hr
        rw [htail_lt hr]
        exact ⟨fun h ↦ absurd h hp.2.not_ge, fun h ↦ absurd (h1_lt.trans_le h) hr.not_gt⟩
    rw [tailQuantile_def, hset, csInf_Ici]
  have htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop := by
    have hsqrt_nhds : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsqrt_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hsqrt_nhds, eventually_mem_nhdsWithin.mono fun _ hp ↦ Real.sqrt_pos.mpr hp⟩
    have hinv_top : Tendsto (fun p : ℝ ↦ (Real.sqrt p)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsqrt_zero
    refine hinv_top.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    exact (hq hp).symm
  have hnot_sv : ¬ Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ) := by
    intro hsv
    have hlim2 := hsv.tendsto_div two_pos
    have hconst : Tendsto (fun p : ℝ ↦ tailQuantile μ (2 * p) / tailQuantile μ p)
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 2)⁻¹) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
      have hp01 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
      have h2p01 : 2 * p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
      rw [hq h2p01, hq hp01, Real.sqrt_mul two_pos.le, mul_inv,
        div_eq_mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hp.1).ne',
        mul_one]
    have heq : (Real.sqrt 2)⁻¹ = 1 := tendsto_nhds_unique hconst hlim2
    have hsq : Real.sqrt 2 = 1 := inv_injective (heq.trans inv_one.symm)
    have hgt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact hgt.ne' hsq
  exact ⟨hμ_prob, hint_μ, htop, hnot_sv⟩

end Papers.arxiv_2201_11390

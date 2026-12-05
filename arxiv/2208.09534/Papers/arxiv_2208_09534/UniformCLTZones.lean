module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.LocalLimitTheorems

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Uniform CLT Density-Ratio Zones and the Exact Gaussian Identity

Formalizes the exact Gaussian identity ($Z_n \sim \mathcal{N}(0, 1)$ when
$X \sim \mathcal{N}(0, 1)$) and the uniform normal-ratio convergence zones $|x| = o(n^{1/6})$
(Equation (1.5)) and $|x| \le |\varepsilon_n| n^{1/2 - 1/m}$ (Section 1, lines 260–265) of
S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's local limit theorem, its refinement, and
related results* (`arXiv:2208.09534v2`), under standard Lean axioms.

## Main declarations

- `normalizedSumDensity_eq_gaussianPDFReal_of_map_eq`: exact identity
  `normalizedSumLaw X P n = gaussianReal 0 1` and
  `normalizedSumDensity X P n x = gaussianPDFReal 0 1 x` for all $n \ge 1$ when
  `P.map X = gaussianReal 0 1`.
- `tendsto_normalizedSumDensity_div_gaussianPDFReal_rpow_zone`,
  `tendsto_sSup_normalizedSumDensity_div_gaussianPDFReal_rpow_zone`,
  `tendsto_normalizedSumDensity_div_gaussianPDFReal_one_sixth`,
  `tendsto_normalizedSumDensity_div_gaussianPDFReal_of_isLittleO_one_sixth`: uniform convergence
  $p_n(x) / \varphi(x) \to 1$ in the zones $|x| \le |\varepsilon_n| n^{1/2 - 1/m}$ and
  $|x| = o(n^{1/6})$ (Equation (1.5)).

## Source correspondence

- `main.tex`, Section 1:
  - Equation (1.5) (lines 210–216): `tendsto_normalizedSumDensity_div_gaussianPDFReal_one_sixth`,
    `tendsto_normalizedSumDensity_div_gaussianPDFReal_of_isLittleO_one_sixth`.
  - Gaussian vanishing-cumulant case and refined uniform CLT zone
    $|x| \le \varepsilon_n n^{1/2 - 1/m}$ (lines 252–268):
    `normalizedSumDensity_eq_gaussianPDFReal_of_map_eq`,
    `tendsto_normalizedSumDensity_div_gaussianPDFReal_rpow_zone`,
    `tendsto_sSup_normalizedSumDensity_div_gaussianPDFReal_rpow_zone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Asymptotics Complex Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

section UniformCLTZones

private lemma abs_exp_sub_one_le_of_abs_le {u R : ℝ} (hu : |u| ≤ R) :
    |Real.exp u - 1| ≤ Real.exp R * |u| := by
  have hR : 0 ≤ R := (abs_nonneg u).trans hu
  have hexpR : 1 ≤ Real.exp R := Real.one_le_exp hR
  have h1 : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := Real.add_one_le_exp (-u)
    rw [Real.exp_neg] at h
    have he := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
    rw [mul_inv_cancel₀ (Real.exp_pos u).ne'] at he
    linarith
  have h2 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h_abs : -u ≤ |u| := neg_le_abs u
    have h_mul : |u| ≤ Real.exp R * |u| := le_mul_of_one_le_left (abs_nonneg u) hexpR
    linarith
  · rcases le_total 0 u with hu0 | hu0
    · have h_abs : u ≤ |u| := le_abs_self u
      have hexp_u : Real.exp u ≤ Real.exp R := Real.exp_le_exp.mpr (h_abs.trans hu)
      have hm1 : u * Real.exp u ≤ u * Real.exp R := mul_le_mul_of_nonneg_left hexp_u hu0
      rw [abs_of_nonneg hu0]; linarith
    · have hexp_u : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
      have hrhs : 0 ≤ Real.exp R * |u| := by positivity
      linarith

/-- **Exact Gaussian case**: if `P.map X = gaussianReal 0 1`, then `normalizedSumLaw X P n =
gaussianReal 0 1` and `normalizedSumDensity X P n x = gaussianPDFReal 0 1 x` for all `n ≥ 1`
and `x : ℝ`. -/
theorem normalizedSumDensity_eq_gaussianPDFReal_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hgauss : P.map X = gaussianReal 0 1) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    normalizedSumLaw X P n = gaussianReal 0 1 ∧
      normalizedSumDensity X P n x = gaussianPDFReal 0 1 x := by
  have hlaw : normalizedSumLaw X P n = gaussianReal 0 1 := by
    have := isProbabilityMeasure_normalizedSumLaw hX n
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_normalizedSumLaw hX n t, hgauss, charFun_gaussianReal, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsq : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hn_pos.le, Complex.ofReal_natCast]
    push_cast
    rw [mul_pow, inv_pow, hsq]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  refine ⟨hlaw, ?_⟩
  rw [normalizedSumDensity_def, hlaw]
  have hint_cf : Integrable (charFun (gaussianReal 0 1)) volume := by
    have hgauss_int : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) volume := by
      simpa [neg_div, div_eq_inv_mul] using
        integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine hgauss_int.mono' (continuous_charFun (μ := gaussianReal 0 1)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [charFun_gaussianReal,
      show (t : ℂ) * (0 : ℝ) * Complex.I - ((1 : ℝ≥0) : ℝ) * (t : ℂ) ^ 2 / 2 =
        ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
    exact le_of_eq (by ring)
  have hwd1 := Measure.eq_withDensity_charFunDensity hint_cf
  have hwd2 : gaussianReal 0 1 =
      volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  have hrn1 := Measure.rnDeriv_withDensity volume
    (Measure.continuous_charFunDensity (μ := gaussianReal 0 1)).measurable.ennreal_ofReal
  have hrn2 := Measure.rnDeriv_withDensity volume
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal
  rw [← hwd1] at hrn1
  rw [← hwd2] at hrn2
  have hae : (gaussianReal 0 1).charFunDensity =ᵐ[volume] gaussianPDFReal 0 1 := by
    filter_upwards [hrn1, hrn2] with y hy1 hy2
    have hof : ENNReal.ofReal ((gaussianReal 0 1).charFunDensity y) =
        ENNReal.ofReal (gaussianPDFReal 0 1 y) := hy1.symm.trans hy2
    rwa [ENNReal.ofReal_eq_ofReal_iff (Measure.charFunDensity_nonneg y)
      (gaussianPDFReal_nonneg 0 1 y)] at hof
  by_contra hne
  have hcont_g : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def 0 1]; fun_prop
  have hpos : 0 < volume {y : ℝ | (gaussianReal 0 1).charFunDensity y ≠ gaussianPDFReal 0 1 y} :=
    (isOpen_ne_fun Measure.continuous_charFunDensity hcont_g).measure_pos volume ⟨x, hne⟩
  have hzero : volume {y : ℝ | (gaussianReal 0 1).charFunDensity y ≠ gaussianPDFReal 0 1 y} = 0 :=
    ae_iff.mp hae
  exact hpos.ne' hzero

/-- **Refined uniform CLT ratio zone (`main.tex` lines 260–265)**:
under the hypotheses of Theorem 1.2, if `3 ≤ m` and `cumulant X k P = 0` for `3 ≤ k < m`, then
for every sequence `ε : ℕ → ℝ` tending to `0`, `p_n(x) / φ(x) → 1` uniformly over all
`|x| ≤ |ε n| * n ^ (1 / 2 - 1 / m)` (for all `n ≥ 2 * n₀`). -/
theorem tendsto_normalizedSumDensity_div_gaussianPDFReal_rpow_zone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ m : ℕ}
    (hX : AEMeasurable X P) (hexp : ∃ b > (0 : ℝ), Integrable (fun ω ↦ Real.exp (b * |X ω|)) P)
    (hmean : ∫ ω, X ω ∂P = 0) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k P = 0) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n : ℕ, 2 * n₀ ≤ n →
        ∀ x : ℝ, |x| ≤ |ε n| * (n : ℝ) ^ (1 / 2 - 1 / (m : ℝ)) →
          |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x - 1| ≤ δ n := by
  obtain ⟨b, hb_pos, hint_b⟩ := hexp
  obtain ⟨hα, hint_α, hbound_α⟩ := exp_abs_rescaled_le_two hX hb_pos hint_b
  set α : ℝ := b / Real.logb 2 (max (∫ ω, Real.exp (b * |X ω|) ∂P) 2)
  change 0 < α at hα
  change Integrable (fun ω ↦ Real.exp (α * |X ω|)) P at hint_α
  change ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2 at hbound_α
  obtain ⟨τ₀, hτ₀_pos, _, _, _, C₂, hC₂_pos, hT12⟩ :=
    richter_local_limit_refined_of_exp_le_two hX hα hint_α hbound_α hmean hsq hM
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hmem : MemLp X 2 P := memLp_of_integrable_exp_abs hX hα hint_α 2
  have hvar : variance X P = 1 := by rw [variance_eq_sub hmem, hmean]; simp [hsq]
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM)
  have hO_lam : cramerSeries X P =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 3) := by
    have h1 := isBigO_cramerSeries_sub_cumulant hX hα hint_α hbound_α hmean hsq hm hzero
    have hpow : (fun τ : ℂ ↦ ‖τ‖ ^ (m - 2)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 3) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right] at hτ
      have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
      rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
      exact pow_le_pow_of_le_one hn hτ (by omega)
    have hlead : (fun τ : ℂ ↦ (cumulant X m P : ℂ) / (m.factorial : ℂ) * τ ^ (m - 3)) =O[𝓝 0]
        fun τ : ℂ ↦ ‖τ‖ ^ (m - 3) :=
      (Asymptotics.isBigO_const_mul_self _ (fun τ : ℂ ↦ τ ^ (m - 3)) (𝓝 0)).trans
        (Asymptotics.isBigO_of_le _ fun τ ↦ by simp)
    exact ((h1.trans hpow).add hlead).congr' (Eventually.of_forall fun τ ↦ by ring) EventuallyEq.rfl
  have hO_mu : richterMu X P =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 2) := by
    have h1 := isBigO_richterMu_sub_cumulant hX hα hint_α hbound_α hmean hsq hm hzero
    have hpow : (fun τ : ℂ ↦ ‖τ‖ ^ (m - 1)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 2) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right] at hτ
      have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
      rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
      exact pow_le_pow_of_le_one hn hτ (by omega)
    have hlead : (fun τ : ℂ ↦ (cumulant X m P : ℂ) / (2 * ((m - 2).factorial : ℂ)) *
        τ ^ (m - 2)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 2) :=
      (Asymptotics.isBigO_const_mul_self _ (fun τ : ℂ ↦ τ ^ (m - 2)) (𝓝 0)).trans
        (Asymptotics.isBigO_of_le _ fun τ ↦ by simp)
    exact ((h1.trans hpow).add hlead).congr' (Eventually.of_forall fun τ ↦ by ring) EventuallyEq.rfl
  obtain ⟨C_lam, hC_lam_ev⟩ := hO_lam.bound
  obtain ⟨r_lam, hr_lam_pos, hr_lam⟩ := Metric.eventually_nhds_iff.mp hC_lam_ev
  obtain ⟨C_mu, hC_mu_ev⟩ := hO_mu.bound
  obtain ⟨r_mu, hr_mu_pos, hr_mu⟩ := Metric.eventually_nhds_iff.mp hC_mu_ev
  set r₀ : ℝ := min τ₀ (min (r_lam / 2) (r_mu / 2))
  have hr₀_pos : 0 < r₀ := lt_min hτ₀_pos (lt_min (half_pos hr_lam_pos) (half_pos hr_mu_pos))
  set C_lam' : ℝ := max C_lam 0
  set C_mu' : ℝ := max C_mu 0
  set tailRate : ℕ → ℝ := fun n ↦
    Real.exp 1 * (C_lam' * |ε n| ^ m + C_mu' * |ε n| ^ (m - 2)) +
      Real.exp 1 * (C₂ * (Real.log n) ^ 3 / (n : ℝ))
  have hε_abs : Tendsto (fun n ↦ |ε n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp hε
  have hlog_tend : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (216 : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (216 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          have := Real.log_nonneg hn1
          positivity)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact log_pow_three_div_le_of_one_le hn)
  have htail_tend : Tendsto tailRate atTop (𝓝 0) := by
    have hp1 : Tendsto (fun n : ℕ ↦ |ε n| ^ m) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : m ≠ 0)] using hε_abs.pow m
    have hp2 : Tendsto (fun n : ℕ ↦ |ε n| ^ (m - 2)) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : m - 2 ≠ 0)] using hε_abs.pow (m - 2)
    have hcomb := ((hp1.const_mul C_lam').add (hp2.const_mul C_mu')).const_mul (Real.exp 1)
    have hlog := (hlog_tend.const_mul C₂).const_mul (Real.exp 1)
    refine (by simpa using hcomb.add hlog :
      Tendsto (fun n : ℕ ↦ Real.exp 1 * (C_lam' * |ε n| ^ m + C_mu' * |ε n| ^ (m - 2)) +
        Real.exp 1 * (C₂ * ((Real.log n) ^ 3 / (n : ℝ)))) atTop (𝓝 0)).congr fun n ↦ ?_
    dsimp only [tailRate]; ring
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      |ε n| ≤ r₀ ∧ C_lam' * |ε n| ^ m + C_mu' * |ε n| ^ (m - 2) ≤ 1 := by
    have h1 : ∀ᶠ n : ℕ in atTop, |ε n| ≤ r₀ :=
      hε_abs.eventually (Metric.closedBall_mem_nhds 0 hr₀_pos) |>.mono fun n hn ↦ by
        simpa [Real.norm_eq_abs] using hn
    have hcomb :
        Tendsto (fun n : ℕ ↦ C_lam' * |ε n| ^ m + C_mu' * |ε n| ^ (m - 2)) atTop (𝓝 0) := by
      have hp1 : Tendsto (fun n : ℕ ↦ |ε n| ^ m) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : m ≠ 0)] using hε_abs.pow m
      have hp2 : Tendsto (fun n : ℕ ↦ |ε n| ^ (m - 2)) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : m - 2 ≠ 0)] using hε_abs.pow (m - 2)
      simpa using (hp1.const_mul C_lam').add (hp2.const_mul C_mu')
    have h2 : ∀ᶠ n : ℕ in atTop, C_lam' * |ε n| ^ m + C_mu' * |ε n| ^ (m - 2) ≤ 1 :=
      hcomb.eventually (ge_mem_nhds zero_lt_one)
    exact h1.and h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 * n₀)).and hsmall_ev)
  let fallback : ℕ → ℝ := fun n ↦
    Real.sqrt 3 * M * (Real.sqrt (2 * Real.pi) *
      Real.exp ((|ε n| * (n : ℝ) ^ (1 / 2 - 1 / (m : ℝ))) ^ 2 / 2)) + 1
  let δ : ℕ → ℝ := fun n ↦ if n < N₀ then fallback n else tailRate n
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    refine htail_tend.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp [δ, not_lt.mpr hn]
  refine ⟨δ, hδ_tend, fun n hn x hx ↦ ?_⟩
  by_cases hn_lt : n < N₀
  · simp only [δ, hn_lt, ↓reduceIte, fallback]
    have hp_nn : 0 ≤ normalizedSumDensity X P n x := normalizedSumDensity_nonneg hX n x
    have hp_le : normalizedSumDensity X P n x ≤ Real.sqrt 3 * M :=
      normalizedSumDensity_le_sqrt_three_mul hX hM hn x
    have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    have hφ_inv := one_div_gaussianPDFReal_le_of_abs_le hx
    have hq_nn : 0 ≤ normalizedSumDensity X P n x / gaussianPDFReal 0 1 x :=
      div_nonneg hp_nn hφ_pos.le
    have hq_le : normalizedSumDensity X P n x / gaussianPDFReal 0 1 x ≤ Real.sqrt 3 * M *
        (Real.sqrt (2 * Real.pi) *
          Real.exp ((|ε n| * (n : ℝ) ^ (1 / 2 - 1 / (m : ℝ))) ^ 2 / 2)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hp_le hφ_inv (by positivity) (by positivity)
    rw [abs_le]
    refine ⟨by linarith, by linarith⟩
  · push Not at hn_lt
    simp only [δ, not_lt.mpr hn_lt, ↓reduceIte]
    obtain ⟨_, hε_r₀, h_exp_le1⟩ := hN₀ n hn_lt
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    set τ : ℝ := x / Real.sqrt n
    have hrpow_div :
        (n : ℝ) ^ (1 / 2 - 1 / (m : ℝ)) / Real.sqrt n = (n : ℝ) ^ (-(1 / (m : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]; congr 1; ring
    have hτ_rpow : |τ| ≤ |ε n| * (n : ℝ) ^ (-(1 / (m : ℝ))) := by
      dsimp only [τ]
      rw [abs_div, abs_of_pos hsn_pos, div_le_iff₀ hsn_pos]
      refine hx.trans_eq ?_
      rw [mul_assoc, ← hrpow_div, div_mul_cancel₀ _ hsn_pos.ne']
    have hn1_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hrpow_le1 : (n : ℝ) ^ (-(1 / (m : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1_cast (by
        rw [neg_nonpos]; positivity)
    have hτ_abs_ε : |τ| ≤ |ε n| := hτ_rpow.trans (mul_le_of_le_one_right (abs_nonneg _) hrpow_le1)
    have hτ_r₀ : |τ| ≤ r₀ := hτ_abs_ε.trans hε_r₀
    have hτ_τ₀ : |τ| ≤ τ₀ := hτ_r₀.trans (min_le_left _ _)
    have hτ_rlam : dist (τ : ℂ) 0 < r_lam := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact hτ_r₀.trans_lt
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr_lam_pos))
    have hτ_rmu : dist (τ : ℂ) 0 < r_mu := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact hτ_r₀.trans_lt
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hr_mu_pos))
    have hlam_bd : |(cramerSeries X P (τ : ℂ)).re| ≤ C_lam' * |τ| ^ (m - 3) := by
      have h1 := hr_lam hτ_rlam
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_abs] at h1
      calc |(cramerSeries X P (τ : ℂ)).re| ≤ ‖cramerSeries X P (τ : ℂ)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ C_lam * |τ| ^ (m - 3) := h1
        _ ≤ C_lam' * |τ| ^ (m - 3) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hmu_bd : |(richterMu X P (τ : ℂ)).re| ≤ C_mu' * |τ| ^ (m - 2) := by
      have h1 := hr_mu hτ_rmu
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_abs] at h1
      calc |(richterMu X P (τ : ℂ)).re| ≤ ‖richterMu X P (τ : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ C_mu * |τ| ^ (m - 2) := h1
        _ ≤ C_mu' * |τ| ^ (m - 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h_nrpow : (n : ℝ) * |τ| ^ m ≤ |ε n| ^ m := by
      have hp := pow_le_pow_left₀ (abs_nonneg τ) hτ_rpow m
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) m, ← Real.rpow_mul hn_pos.le,
        show (-(1 / (m : ℝ))) * (m : ℝ) = -1 by field_simp [hm_pos.ne'],
        Real.rpow_neg_one] at hp
      have hm := mul_le_mul_of_nonneg_left hp hn_pos.le
      rwa [mul_left_comm, mul_inv_cancel₀ hn_pos.ne', mul_one] at hm
    have h_exp_arg : |(n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re -
        (richterMu X P (τ : ℂ)).re| ≤ C_lam' * |ε n| ^ m + C_mu' * |ε n| ^ (m - 2) := by
      have hterm1 : |(n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re| ≤ C_lam' * |ε n| ^ m := by
        rw [abs_mul, abs_mul, abs_of_nonneg hn_pos.le, abs_pow]
        calc (n : ℝ) * |τ| ^ 3 * |(cramerSeries X P (τ : ℂ)).re|
            ≤ (n : ℝ) * |τ| ^ 3 * (C_lam' * |τ| ^ (m - 3)) :=
              mul_le_mul_of_nonneg_left hlam_bd (by positivity)
          _ = C_lam' * ((n : ℝ) * (|τ| ^ 3 * |τ| ^ (m - 3))) := by ring
          _ = C_lam' * ((n : ℝ) * |τ| ^ m) := by
              rw [← pow_add, show 3 + (m - 3) = m by omega]
          _ ≤ C_lam' * |ε n| ^ m := mul_le_mul_of_nonneg_left h_nrpow (le_max_right _ _)
      have hterm2 : |(richterMu X P (τ : ℂ)).re| ≤ C_mu' * |ε n| ^ (m - 2) :=
        hmu_bd.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg τ) hτ_abs_ε (m - 2)) (le_max_right _ _))
      exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
    set u : ℝ := (n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re - (richterMu X P (τ : ℂ)).re
    set F : ℝ := Real.exp u
    set R : ℝ := normalizedSumDensity X P n x / gaussianPDFReal 0 1 x
    have hF_sub : |F - 1| ≤ Real.exp 1 * (C_lam' * |ε n| ^ m + C_mu' * |ε n| ^ (m - 2)) :=
      (abs_exp_sub_one_le_of_abs_le (h_exp_arg.trans h_exp_le1)).trans
        (mul_le_mul_of_nonneg_left h_exp_arg (Real.exp_pos 1).le)
    have hF_le : F ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((le_abs_self u).trans (h_exp_arg.trans h_exp_le1))
    have hT12_n := (hT12 hn hτ_τ₀).1
    have hsplit : R - 1 = F * (R / F - 1) + (F - 1) := by
      have hF_ne : F ≠ 0 := (Real.exp_pos u).ne'
      field_simp [hF_ne]; ring
    rw [hsplit]
    have htri := abs_add_le (F * (R / F - 1)) (F - 1)
    rw [abs_mul, abs_of_pos (Real.exp_pos u)] at htri
    have hm1 : F * |R / F - 1| ≤ Real.exp 1 * (C₂ * (Real.log n) ^ 3 / (n : ℝ)) :=
      mul_le_mul hF_le hT12_n (abs_nonneg _) (Real.exp_pos 1).le
    dsimp only [tailRate]
    linarith

/-- Supremum (`sSup`) form of `tendsto_normalizedSumDensity_div_gaussianPDFReal_rpow_zone` over the
compact symmetric intervals `[-|ε n| n^{1/2 - 1/m}, |ε n| n^{1/2 - 1/m}]`. -/
theorem tendsto_sSup_normalizedSumDensity_div_gaussianPDFReal_rpow_zone {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ m : ℕ}
    (hX : AEMeasurable X P) (hexp : ∃ b > (0 : ℝ), Integrable (fun ω ↦ Real.exp (b * |X ω|)) P)
    (hmean : ∫ ω, X ω ∂P = 0) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k P = 0) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
        |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x - 1|) ''
        {x : ℝ | |x| ≤ |ε n| * (n : ℝ) ^ (1 / 2 - 1 / (m : ℝ))}))
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hbd⟩ := tendsto_normalizedSumDensity_div_gaussianPDFReal_rpow_zone hX hexp hmean
    hsq hM hm hzero hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * n₀)] with n hn
    refine (abs_nonneg (normalizedSumDensity X P n 0 / gaussianPDFReal 0 1 0 - 1)).trans
      (le_csSup ?_ ?_)
    · refine ⟨δ n, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact hbd n hn x hx
    · refine ⟨0, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, abs_zero]
      exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop (2 * n₀)] with n hn
    refine csSup_le ?_ ?_
    · refine ⟨|normalizedSumDensity X P n 0 / gaussianPDFReal 0 1 0 - 1|, 0, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, abs_zero]
      exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · rintro y ⟨x, hx, rfl⟩
      exact hbd n hn x hx

/-- **Equation (1.5) (`main.tex` lines 210–216)**: under the conditions of Theorem 1.1,
$p_n(x) / \varphi(x) \to 1$ as $n \to \infty$ uniformly in the region $|x| = o(n^{1/6})$. -/
theorem tendsto_normalizedSumDensity_div_gaussianPDFReal_one_sixth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ : ℕ}
    (hX : AEMeasurable X P) (hexp : ∃ b > (0 : ℝ), Integrable (fun ω ↦ Real.exp (b * |X ω|)) P)
    (hmean : ∫ ω, X ω ∂P = 0) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n : ℕ, 2 * n₀ ≤ n →
        ∀ x : ℝ, |x| ≤ |ε n| * (n : ℝ) ^ (1 / 6 : ℝ) →
          |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x - 1| ≤ δ n := by
  have h1 := tendsto_normalizedSumDensity_div_gaussianPDFReal_rpow_zone hX hexp hmean hsq hM
    (m := 3) le_rfl (fun k hk3 hklt ↦ by omega) hε
  simpa only [show (1 / 2 - 1 / ((3 : ℕ) : ℝ) : ℝ) = 1 / 6 by norm_num] using h1

/-- Sequential $x_n = o(n^{1/6})$ form of **Equation (1.5)**: $p_n(x_n) / \varphi(x_n) \to 1$. -/
theorem tendsto_normalizedSumDensity_div_gaussianPDFReal_of_isLittleO_one_sixth {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ : ℕ}
    (hX : AEMeasurable X P) (hexp : ∃ b > (0 : ℝ), Integrable (fun ω ↦ Real.exp (b * |X ω|)) P)
    (hmean : ∫ ω, X ω ∂P = 0) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    {x : ℕ → ℝ} (hx : x =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 : ℝ)) :
    Tendsto (fun n : ℕ ↦ normalizedSumDensity X P n (x n) / gaussianPDFReal 0 1 (x n))
      atTop (𝓝 1) := by
  let ε : ℕ → ℝ := fun n ↦ |x n| / (n : ℝ) ^ (1 / 6 : ℝ)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (hx.tendsto_div_nhds_zero).abs
    simpa [ε, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h
  obtain ⟨δ, hδ, hbd⟩ :=
    tendsto_normalizedSumDensity_div_gaussianPDFReal_one_sixth hX hexp hmean hsq hM hε
  have hdiff : Tendsto (fun n : ℕ ↦
      normalizedSumDensity X P n (x n) / gaussianPDFReal 0 1 (x n) - 1) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hδ (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (max (2 * n₀) 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    rw [Real.norm_eq_abs]
    refine hbd n (le_trans (le_max_left _ _) hn) (x n) ?_
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hn_pos.le), div_mul_cancel₀ _ hn_pos.ne']
  simpa using hdiff.add_const 1

end UniformCLTZones

end Papers.arxiv_2208_09534

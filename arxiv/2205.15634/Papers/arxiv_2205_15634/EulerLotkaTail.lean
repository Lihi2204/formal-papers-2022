module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Demongeot, Quentin Griette, Yvon
   Maday, Pierre Magal, "A Kermack-McKendrick model with age of infection starting from a single
   or multiple cohorts of infected patients", arXiv:2205.15634,
   https://arxiv.org/abs/2205.15634, DOI: https://doi.org/10.1098/rspa.2022.0381. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15634.RenewalAndIdentifiability

/-!
# Finite-Horizon Tail Renewal Equation and Euler–Lotka Non-Identifiability

Autonomous finite-horizon tail renewal reduction when infectiousness vanishes above $a_+$, the
Euler–Lotka characteristic equation on exponential trajectories, normalized Euler–Lotka kernels,
and non-identifiability of $R_0(a)$ and $R_0$ when initial cohort data are neglected.

## Main declarations

`renewal_tail_eq_of_support_le`, `basicReproductionNumber_eq_intervalIntegral_of_support_le`,
`exp_satisfies_tail_renewal_iff_lotka`, `normalizedLotkaKernel`, `lotkaIntegral_pos`,
`continuousOn_normalizedLotkaKernel`, `normalizedLotkaKernel_nonneg`,
`normalizedLotkaKernel_eq_zero_of_ge`, `lotka_eq_one_normalizedLotkaKernel`,
`exp_tail_renewal_normalizedLotkaKernel`, `exists_distinct_lotka_kernels_same_exponential_tail`.

## Source correspondence

`DGMM-Juin-02-2022.tex` (`arXiv:2205.15634v2`):
* Section 1 continuous-time tail analysis: finite-horizon assumption `\label{1.3}`, autonomous
  tail renewal equation `\label{1.4}`, Euler–Lotka characteristic equation `\label{1.5}`,
  normalized kernel construction, and non-identifiability without initial cohort data
  (lines 257–281, 335–337).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Tail Renewal Equation, Euler–Lotka Normalization, and Non-Identifiability -/

/-- When the daily reproduction kernel vanishes for all ages $a \ge a_+$ ($a_+ \ge 0$), any linear
single-cohort renewal solution satisfies the autonomous tail renewal equation
$N(t) = \int_0^{a_+} R_0(s)\,N(t - s)\,ds$ for all $t \ge t_0 + a_+$. -/
theorem renewal_tail_eq_of_support_le {t₀ I₀ a_plus : ℝ} {R₀ N : ℝ → ℝ}
    (ha_plus : 0 ≤ a_plus) (hsupp : ∀ a ≥ a_plus, R₀ a = 0)
    (hsol : IsLinearRenewalSolution t₀ I₀ R₀ N) :
    ∀ t ≥ t₀ + a_plus, N t = ∫ s in 0..a_plus, R₀ s * N (t - s) := by
  intro t ht
  have ht₀ : t ≥ t₀ := by linarith
  have hge : t - t₀ ≥ a_plus := by linarith
  rw [isLinearRenewalSolution_iff.mp hsol t ht₀, hsupp (t - t₀) hge, zero_mul, zero_add,
    intervalIntegral.integral_of_le (ha_plus.trans hge), intervalIntegral.integral_of_le ha_plus,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  by_cases hs0 : 0 < s
  · by_cases hsp : s ≤ a_plus
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 (t - t₀) from ⟨hs0, hsp.trans hge⟩),
        Set.indicator_of_mem (show s ∈ Set.Ioc 0 a_plus from ⟨hs0, hsp⟩)]
    · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioc 0 a_plus ↦ hsp h.2)]
      by_cases hst : s ≤ t - t₀
      · rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 (t - t₀) from ⟨hs0, hst⟩),
          hsupp s (le_of_not_ge hsp), zero_mul]
      · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioc 0 (t - t₀) ↦ hst h.2)]
  · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioc 0 (t - t₀) ↦ hs0 h.1),
      Set.indicator_of_notMem (fun h : s ∈ Set.Ioc 0 a_plus ↦ hs0 h.1)]

/-- When $R_0(a) = 0$ for all $a \ge a_+$ ($a_+ \ge 0$), the basic reproduction number reduces to
the finite-horizon integral $\int_0^{a_+} R_0(a)\,da$. -/
theorem basicReproductionNumber_eq_intervalIntegral_of_support_le {a_plus : ℝ} {R₀ : ℝ → ℝ}
    (ha_plus : 0 ≤ a_plus) (hsupp : ∀ a ≥ a_plus, R₀ a = 0) :
    basicReproductionNumber R₀ = ∫ a in 0..a_plus, R₀ a := by
  rw [basicReproductionNumber_apply, ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    intervalIntegral.integral_of_le ha_plus, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  by_cases ha0 : 0 < a
  · by_cases hap : a ≤ a_plus
    · rw [Set.indicator_of_mem (show a ∈ Set.Ioi (0 : ℝ) from ha0),
        Set.indicator_of_mem (show a ∈ Set.Ioc 0 a_plus from ⟨ha0, hap⟩)]
    · rw [Set.indicator_of_mem (show a ∈ Set.Ioi (0 : ℝ) from ha0),
        Set.indicator_of_notMem (fun h : a ∈ Set.Ioc 0 a_plus ↦ hap h.2),
        hsupp a (le_of_not_ge hap)]
  · rw [Set.indicator_of_notMem (show a ∉ Set.Ioi (0 : ℝ) from ha0),
      Set.indicator_of_notMem (fun h : a ∈ Set.Ioc 0 a_plus ↦ ha0 h.1)]

/-- Equivalence between the autonomous tail renewal equation for an exponential trajectory
$N(t) = N_0 e^{\lambda t}$ ($N_0 \ne 0$) and the Euler–Lotka characteristic equation
$1 = \int_0^{a_+} R_0(s) e^{-\lambda s}\,ds$. -/
theorem exp_satisfies_tail_renewal_iff_lotka {t₀ a_plus N₀ lam : ℝ} {R₀ : ℝ → ℝ}
    (hN₀ : N₀ ≠ 0) :
    (∀ t ≥ t₀ + a_plus,
        N₀ * Real.exp (lam * t) =
          ∫ s in 0..a_plus, R₀ s * (N₀ * Real.exp (lam * (t - s)))) ↔
      1 = ∫ s in 0..a_plus, R₀ s * Real.exp (-lam * s) := by
  have hfactor : ∀ t : ℝ,
      (∫ s in 0..a_plus, R₀ s * (N₀ * Real.exp (lam * (t - s)))) =
        (N₀ * Real.exp (lam * t)) * ∫ s in 0..a_plus, R₀ s * Real.exp (-lam * s) := fun t ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (lam * (t - s)) = Real.exp (lam * t) * Real.exp (-lam * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  constructor
  · intro h
    have ht := h (t₀ + a_plus) le_rfl
    rw [hfactor] at ht
    have hne : N₀ * Real.exp (lam * (t₀ + a_plus)) ≠ 0 :=
      mul_ne_zero hN₀ (Real.exp_pos _).ne'
    exact mul_left_cancel₀ hne (by simpa [mul_one] using ht)
  · intro hlotka t _ht
    rw [hfactor, ← hlotka, mul_one]

/-- Normalized Euler–Lotka reproduction kernel
$R_0(a) = \chi(a) / \int_0^{a_+} \chi(s) e^{-\lambda s}\,ds$ associated with a profile $\chi$. -/
def normalizedLotkaKernel (a_plus lam : ℝ) (χ : ℝ → ℝ) (a : ℝ) : ℝ :=
  χ a / ∫ s in 0..a_plus, χ s * Real.exp (-lam * s)

/-- Definitional unfolding of `normalizedLotkaKernel`. -/
theorem normalizedLotkaKernel_def (a_plus lam : ℝ) (χ : ℝ → ℝ) :
    normalizedLotkaKernel a_plus lam χ =
      fun a ↦ χ a / ∫ s in 0..a_plus, χ s * Real.exp (-lam * s) := by rfl

@[simp, grind =]
theorem normalizedLotkaKernel_apply (a_plus lam : ℝ) (χ : ℝ → ℝ) (a : ℝ) :
    normalizedLotkaKernel a_plus lam χ a =
      χ a / ∫ s in 0..a_plus, χ s * Real.exp (-lam * s) := by rfl

section NormalizedLotka

variable {a_plus : ℝ} {χ : ℝ → ℝ}
  (ha_plus : 0 < a_plus) (hχc : ContinuousOn χ (Set.Ici 0))
  (hχ₀ : ∀ a ≥ 0, 0 ≤ χ a) (hχ_supp : ∀ a ≥ a_plus, χ a = 0)
  (hχ_ne : ∃ a ≥ 0, χ a ≠ 0)

include ha_plus hχc hχ₀ hχ_supp hχ_ne in
/-- Strict positivity of the Euler–Lotka normalizing integral
$\int_0^{a_+} \chi(s) e^{-\lambda s}\,ds > 0$ for any continuous, nonnegative, non-null profile
$\chi$ on $[0, \infty)$ vanishing on $[a_+, \infty)$. -/
theorem lotkaIntegral_pos (lam : ℝ) :
    0 < ∫ s in 0..a_plus, χ s * Real.exp (-lam * s) := by
  rcases hχ_ne with ⟨a₀, ha₀, hχa₀⟩
  have ha₀_lt : a₀ < a_plus := by
    by_contra hge
    exact hχa₀ (hχ_supp a₀ (not_lt.mp hge))
  have hχa₀_pos : 0 < χ a₀ := lt_of_le_of_ne (hχ₀ a₀ ha₀) (Ne.symm hχa₀)
  refine intervalIntegral.integral_pos ha_plus ?_ ?_ ?_
  · exact (hχc.mono Set.Icc_subset_Ici_self).mul
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-lam * s)).continuousOn
  · exact fun s hs ↦ mul_nonneg (hχ₀ s hs.1.le) (Real.exp_pos _).le
  · exact ⟨a₀, ⟨ha₀, ha₀_lt.le⟩, mul_pos hχa₀_pos (Real.exp_pos _)⟩

variable {lam : ℝ}

include hχc in
/-- Continuity of `normalizedLotkaKernel` on $[0, \infty)$ when $\chi$ is continuous on
$[0, \infty)$. -/
theorem continuousOn_normalizedLotkaKernel :
    ContinuousOn (normalizedLotkaKernel a_plus lam χ) (Set.Ici 0) :=
  hχc.div_const _

include ha_plus hχc hχ₀ hχ_supp hχ_ne in
/-- Nonnegativity of `normalizedLotkaKernel` on $[0, \infty)$. -/
theorem normalizedLotkaKernel_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ normalizedLotkaKernel a_plus lam χ a :=
  div_nonneg (hχ₀ a ha) (lotkaIntegral_pos ha_plus hχc hχ₀ hχ_supp hχ_ne lam).le

include hχ_supp in
/-- Vanishing of `normalizedLotkaKernel` for all infection ages $a \ge a_+$. -/
theorem normalizedLotkaKernel_eq_zero_of_ge {a : ℝ} (ha : a ≥ a_plus) :
    normalizedLotkaKernel a_plus lam χ a = 0 := by
  rw [normalizedLotkaKernel_apply, hχ_supp a ha, zero_div]

include ha_plus hχc hχ₀ hχ_supp hχ_ne in
/-- Euler–Lotka characteristic identity
$1 = \int_0^{a_+} R_0(s) e^{-\lambda s}\,ds$ for `normalizedLotkaKernel`. -/
theorem lotka_eq_one_normalizedLotkaKernel :
    1 = ∫ s in 0..a_plus, normalizedLotkaKernel a_plus lam χ s * Real.exp (-lam * s) := by
  have hpos := lotkaIntegral_pos ha_plus hχc hχ₀ hχ_supp hχ_ne lam
  have hrew : (fun s : ℝ ↦ normalizedLotkaKernel a_plus lam χ s * Real.exp (-lam * s)) =
      fun s : ℝ ↦ (1 / ∫ u in 0..a_plus, χ u * Real.exp (-lam * u)) *
        (χ s * Real.exp (-lam * s)) := funext fun s ↦ by
    rw [normalizedLotkaKernel_apply]; ring
  rw [hrew, intervalIntegral.integral_const_mul, one_div, inv_mul_cancel₀ hpos.ne']

include ha_plus hχc hχ₀ hχ_supp hχ_ne in
/-- For any $t_0, N_0 \in \mathbb{R}$, the exponential trajectory $N(t) = N_0 e^{\lambda t}$
satisfies the autonomous tail renewal equation with `normalizedLotkaKernel` for all
$t \ge t_0 + a_+$. -/
theorem exp_tail_renewal_normalizedLotkaKernel (t₀ N₀ : ℝ) :
    ∀ t ≥ t₀ + a_plus,
      N₀ * Real.exp (lam * t) =
        ∫ s in 0..a_plus,
          normalizedLotkaKernel a_plus lam χ s * (N₀ * Real.exp (lam * (t - s))) := by
  by_cases hN₀ : N₀ = 0
  · subst hN₀; simp
  · exact (exp_satisfies_tail_renewal_iff_lotka hN₀).mpr
      (lotka_eq_one_normalizedLotkaKernel ha_plus hχc hχ₀ hχ_supp hχ_ne)

end NormalizedLotka

/-- Non-identifiability of the daily and basic reproduction numbers from an exponential epidemic
tail when initial data are neglected: for any $a_+ > 0$, $\lambda > 0$, $t_0 \in \mathbb{R}$, and
$N_0 > 0$, there exist two continuous nonnegative kernels $R_1, R_2$ vanishing on $[a_+, \infty)$
with distinct basic reproduction numbers ($R_0(R_1) \ne R_0(R_2)$, hence $R_1 \ne R_2$ on
$[0, \infty)$) that both satisfy $N(t) = \int_0^{a_+} R_i(s)\,N(t - s)\,ds$ for
$N(t) = N_0 e^{\lambda t}$ on $[t_0 + a_+, \infty)$. -/
theorem exists_distinct_lotka_kernels_same_exponential_tail
    {a_plus lam : ℝ} (ha_plus : 0 < a_plus) (hlam : 0 < lam) (t₀ : ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    ∃ R₁ R₂ : ℝ → ℝ,
      ContinuousOn R₁ (Set.Ici 0) ∧ ContinuousOn R₂ (Set.Ici 0) ∧
      (∀ a ≥ 0, 0 ≤ R₁ a) ∧ (∀ a ≥ 0, 0 ≤ R₂ a) ∧
      (∀ a ≥ a_plus, R₁ a = 0) ∧ (∀ a ≥ a_plus, R₂ a = 0) ∧
      basicReproductionNumber R₁ ≠ basicReproductionNumber R₂ ∧ ¬ Set.EqOn R₁ R₂ (Set.Ici 0) ∧
      (∀ t ≥ t₀ + a_plus,
        N₀ * Real.exp (lam * t) = ∫ s in 0..a_plus, R₁ s * (N₀ * Real.exp (lam * (t - s)))) ∧
      (∀ t ≥ t₀ + a_plus,
        N₀ * Real.exp (lam * t) = ∫ s in 0..a_plus, R₂ s * (N₀ * Real.exp (lam * (t - s)))) := by
  let χ₁ : ℝ → ℝ := fun a ↦ max 0 (a_plus / 4 - |a - a_plus / 4|)
  let χ₂ : ℝ → ℝ := fun a ↦ max 0 (a_plus / 4 - |a - 3 * a_plus / 4|)
  let R₁ := normalizedLotkaKernel a_plus lam χ₁
  let R₂ := normalizedLotkaKernel a_plus lam χ₂
  have hχ₁c : Continuous χ₁ := by fun_prop
  have hχ₂c : Continuous χ₂ := by fun_prop
  have hχ₁₀ : ∀ a ≥ 0, 0 ≤ χ₁ a := fun _ _ ↦ le_max_left 0 _
  have hχ₂₀ : ∀ a ≥ 0, 0 ≤ χ₂ a := fun _ _ ↦ le_max_left 0 _
  have hχ₁_half : ∀ a ≥ a_plus / 2, χ₁ a = 0 := fun a ha ↦ by
    dsimp only [χ₁]; rw [abs_of_nonneg (by linarith), max_eq_left_iff]; linarith
  have hχ₁_supp : ∀ a ≥ a_plus, χ₁ a = 0 := fun a ha ↦ hχ₁_half a (by linarith)
  have hχ₂_supp : ∀ a ≥ a_plus, χ₂ a = 0 := fun a ha ↦ by
    dsimp only [χ₂]; rw [abs_of_nonneg (by linarith), max_eq_left_iff]; linarith
  have hχ₂_low : ∀ a ≤ a_plus / 2, χ₂ a = 0 := fun a ha ↦ by
    dsimp only [χ₂]; rw [abs_of_nonpos (by linarith), max_eq_left_iff]; linarith
  have hχ₁_at : χ₁ (a_plus / 4) = a_plus / 4 := by
    dsimp only [χ₁]; rw [sub_self, abs_zero, sub_zero, max_eq_right (by linarith)]
  have hχ₂_at : χ₂ (3 * a_plus / 4) = a_plus / 4 := by
    dsimp only [χ₂]; rw [sub_self, abs_zero, sub_zero, max_eq_right (by linarith)]
  have hχ₁_ne : ∃ a ≥ 0, χ₁ a ≠ 0 := ⟨a_plus / 4, by linarith, by rw [hχ₁_at]; linarith⟩
  have hχ₂_ne : ∃ a ≥ 0, χ₂ a ≠ 0 := ⟨3 * a_plus / 4, by linarith, by rw [hχ₂_at]; linarith⟩
  have hR₁_supp : ∀ a ≥ a_plus, R₁ a = 0 :=
    fun _ ha ↦ normalizedLotkaKernel_eq_zero_of_ge hχ₁_supp ha
  have hR₂_supp : ∀ a ≥ a_plus, R₂ a = 0 :=
    fun _ ha ↦ normalizedLotkaKernel_eq_zero_of_ge hχ₂_supp ha
  have hL₁_pos := lotkaIntegral_pos ha_plus hχ₁c.continuousOn hχ₁₀ hχ₁_supp hχ₁_ne lam
  have hL₂_pos := lotkaIntegral_pos ha_plus hχ₂c.continuousOn hχ₂₀ hχ₂_supp hχ₂_ne lam
  have hBR₁ : basicReproductionNumber R₁ =
      (∫ a in 0..a_plus, χ₁ a) / ∫ s in 0..a_plus, χ₁ s * Real.exp (-lam * s) := by
    rw [basicReproductionNumber_eq_intervalIntegral_of_support_le ha_plus.le hR₁_supp]
    simp only [R₁, normalizedLotkaKernel_apply, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have hBR₂ : basicReproductionNumber R₂ =
      (∫ a in 0..a_plus, χ₂ a) / ∫ s in 0..a_plus, χ₂ s * Real.exp (-lam * s) := by
    rw [basicReproductionNumber_eq_intervalIntegral_of_support_le ha_plus.le hR₂_supp]
    simp only [R₂, normalizedLotkaKernel_apply, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have hlt₁ : (∫ s in 0..a_plus, χ₁ s) * Real.exp (-lam * (a_plus / 2)) <
      ∫ s in 0..a_plus, χ₁ s * Real.exp (-lam * s) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ha_plus
      (hχ₁c.mul continuous_const).continuousOn
      (by fun_prop : Continuous fun s : ℝ ↦ χ₁ s * Real.exp (-lam * s)).continuousOn ?_ ?_
    · intro s hs
      by_cases hsh : s ≤ a_plus / 2
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hχ₁₀ s hs.1.le)
        nlinarith
      · rw [hχ₁_half s (le_of_not_ge hsh), zero_mul, zero_mul]
    · refine ⟨a_plus / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hχ₁_at]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by linarith)
      nlinarith
  have hle₂ : (∫ s in 0..a_plus, χ₂ s * Real.exp (-lam * s)) ≤
      (∫ s in 0..a_plus, χ₂ s) * Real.exp (-lam * (a_plus / 2)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on ha_plus.le
      ((by fun_prop : Continuous fun s : ℝ ↦ χ₂ s * Real.exp (-lam * s)).intervalIntegrable
        0 a_plus)
      ((hχ₂c.mul continuous_const).intervalIntegrable 0 a_plus) fun s hs ↦ ?_
    by_cases hsh : s ≤ a_plus / 2
    · rw [hχ₂_low s hsh, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hχ₂₀ s hs.1)
      nlinarith
  have hBR₁_lt : basicReproductionNumber R₁ < Real.exp (lam * (a_plus / 2)) := by
    rw [hBR₁, div_lt_iff₀ hL₁_pos]
    calc ∫ a in 0..a_plus, χ₁ a
        = (∫ a in 0..a_plus, χ₁ a) *
            (Real.exp (-lam * (a_plus / 2)) * Real.exp (lam * (a_plus / 2))) := by
            rw [← Real.exp_add]; simp
      _ = ((∫ a in 0..a_plus, χ₁ a) * Real.exp (-lam * (a_plus / 2))) *
            Real.exp (lam * (a_plus / 2)) := by ring
      _ < (∫ s in 0..a_plus, χ₁ s * Real.exp (-lam * s)) * Real.exp (lam * (a_plus / 2)) :=
            mul_lt_mul_of_pos_right hlt₁ (Real.exp_pos _)
      _ = Real.exp (lam * (a_plus / 2)) * ∫ s in 0..a_plus, χ₁ s * Real.exp (-lam * s) :=
            mul_comm _ _
  have hBR₂_ge : Real.exp (lam * (a_plus / 2)) ≤ basicReproductionNumber R₂ := by
    rw [hBR₂, le_div_iff₀ hL₂_pos]
    calc Real.exp (lam * (a_plus / 2)) * ∫ s in 0..a_plus, χ₂ s * Real.exp (-lam * s)
        ≤ Real.exp (lam * (a_plus / 2)) *
            ((∫ s in 0..a_plus, χ₂ s) * Real.exp (-lam * (a_plus / 2))) :=
            mul_le_mul_of_nonneg_left hle₂ (Real.exp_pos _).le
      _ = (∫ s in 0..a_plus, χ₂ s) *
            (Real.exp (lam * (a_plus / 2)) * Real.exp (-lam * (a_plus / 2))) := by ring
      _ = ∫ s in 0..a_plus, χ₂ s := by rw [← Real.exp_add]; simp
  have hBR_ne : basicReproductionNumber R₁ ≠ basicReproductionNumber R₂ :=
    (hBR₁_lt.trans_le hBR₂_ge).ne
  have hnot_eqOn : ¬ Set.EqOn R₁ R₂ (Set.Ici 0) := fun heq ↦
    hBR_ne (by
      rw [basicReproductionNumber_apply, basicReproductionNumber_apply]
      exact setIntegral_congr_fun measurableSet_Ici heq)
  exact ⟨R₁, R₂,
    continuousOn_normalizedLotkaKernel hχ₁c.continuousOn,
    continuousOn_normalizedLotkaKernel hχ₂c.continuousOn,
    fun _ ha ↦ normalizedLotkaKernel_nonneg ha_plus hχ₁c.continuousOn hχ₁₀ hχ₁_supp hχ₁_ne ha,
    fun _ ha ↦ normalizedLotkaKernel_nonneg ha_plus hχ₂c.continuousOn hχ₂₀ hχ₂_supp hχ₂_ne ha,
    hR₁_supp, hR₂_supp, hBR_ne, hnot_eqOn,
    (exp_satisfies_tail_renewal_iff_lotka hN₀.ne').mpr
      (lotka_eq_one_normalizedLotkaKernel ha_plus hχ₁c.continuousOn hχ₁₀ hχ₁_supp hχ₁_ne),
    (exp_satisfies_tail_renewal_iff_lotka hN₀.ne').mpr
      (lotka_eq_one_normalizedLotkaKernel ha_plus hχ₂c.continuousOn hχ₂₀ hχ₂_supp hχ₂_ne)⟩

end Papers.arxiv_2205_15634

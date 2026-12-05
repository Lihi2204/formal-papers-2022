module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Gilles Mordant, "Extrema
   of multinomial assignment process", arXiv:2209.05028, https://arxiv.org/abs/2209.05028.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05028.Defs
public import Papers.arxiv_2209_05028.BinomialAndGreedy
public import Papers.arxiv_2209_05028.QuasiGaussian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical Regime for Multinomial Assignment Extrema (Theorem 2)

Formalization under standard Lean axioms of Theorem 2 of Mikhail Lifshits
and Gilles Mordant, *Extrema of multinomial assignment process* (`arXiv:2209.05028v1`):

1. **Critical-zone Cramér rate function and roots (`\eqref{Hstar}`, `\eqref{tHstar}`)**:
   `cramerRate H = H * Real.log H - (H - 1)`, upper root `criticalUpperRoot c > 1` ($c > 0$),
   lower root `criticalLowerRoot c ∈ (0, 1)` ($c > 1$), uniqueness, strict monotonicity, and
   continuity.
2. **Critical regime (Theorem 2, )**:
   under $m_n p_n / \log n \to c$ (`\eqref{critical}`),
   `tendsto_integral_prefixSup_div_log_critical` ($c > 0$),
   `tendsto_integral_prefixInf_div_log_critical` ($c > 1$),
   `tendsto_integral_maxAssignment_div_critical` ($c > 0$), and
   `tendsto_integral_minAssignment_div_critical` ($c > 1$), plus `HasMultinomialMatrixLaw`
   counterparts and the concrete non-vacuity witness `witness_critical`.

## Main declarations

* `Papers.arxiv_2209_05028.cramerRate`
* `Papers.arxiv_2209_05028.criticalUpperRoot`, `Papers.arxiv_2209_05028.criticalLowerRoot`
* `Papers.arxiv_2209_05028.tendsto_integral_prefixSup_div_log_critical_window`
* `Papers.arxiv_2209_05028.tendsto_integral_prefixSup_div_log_critical`
* `Papers.arxiv_2209_05028.tendsto_integral_prefixInf_div_log_critical_window`
* `Papers.arxiv_2209_05028.tendsto_integral_prefixInf_div_log_critical`
* `Papers.arxiv_2209_05028.tendsto_integral_maxAssignment_div_critical`
* `Papers.arxiv_2209_05028.tendsto_integral_minAssignment_div_critical`
* `Papers.arxiv_2209_05028.HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_critical`
* `Papers.arxiv_2209_05028.HasMultinomialMatrixLaw.tendsto_integral_minAssignment_div_critical`
* `Papers.arxiv_2209_05028.witness_critical`

## Source correspondence

- `main.tex`, Section 1.1 (, `\eqref{Hstar}`,
  `\eqref{tHstar}`, lines 172–208) and Section 2 (lines 438–717): `cramerRate`,
  `criticalUpperRoot`, `criticalLowerRoot`,
  `tendsto_integral_prefixSup_div_log_critical_window`,
  `tendsto_integral_prefixSup_div_log_critical`,
  `tendsto_integral_prefixInf_div_log_critical_window`,
  `tendsto_integral_prefixInf_div_log_critical`,
  `tendsto_integral_maxAssignment_div_critical`,
  `tendsto_integral_minAssignment_div_critical`,
  `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_critical`,
  `HasMultinomialMatrixLaw.tendsto_integral_minAssignment_div_critical`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2209_05028

/-! ### Cramér rate function and roots (`\eqref{Hstar}`, `\eqref{tHstar}`) -/

section CriticalRoots

/-- Large-deviation Cramér rate function $I(H) = H \log H - (H - 1)$ appearing in `\eqref{Hstar}`
and `\eqref{tHstar}`. -/
def cramerRate (H : ℝ) : ℝ := H * Real.log H - (H - 1)

/-- Definitional formula for `cramerRate`. -/
theorem cramerRate_def (H : ℝ) : cramerRate H = H * Real.log H - (H - 1) := (rfl)

/-- Value `cramerRate 0 = 1`. -/
@[simp] theorem cramerRate_zero : cramerRate 0 = 1 := by simp [cramerRate]

/-- Value `cramerRate 1 = 0`. -/
@[simp] theorem cramerRate_one : cramerRate 1 = 0 := by simp [cramerRate]

private lemma cramerRate_eq_negMulLog : cramerRate = fun H ↦ -Real.negMulLog H - (H - 1) := by
  ext H; simp [cramerRate, Real.negMulLog_eq_neg]

/-- Continuity of `cramerRate` on `ℝ`. -/
theorem continuous_cramerRate : Continuous cramerRate := by
  rw [cramerRate_eq_negMulLog]
  exact Real.continuous_negMulLog.neg.sub (continuous_id.sub continuous_const)

private lemma hasDerivAt_cramerRate {H : ℝ} (hH : H ≠ 0) :
    HasDerivAt cramerRate (Real.log H) H := by
  rw [cramerRate_eq_negMulLog]
  exact ((Real.hasDerivAt_negMulLog hH).neg.sub ((hasDerivAt_id H).sub_const 1)).congr_deriv
    (by ring)

/-- `cramerRate` is strictly antitone on `[0, 1]`. -/
theorem strictAntiOn_cramerRate_Icc : StrictAntiOn cramerRate (Set.Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuous_cramerRate.continuousOn fun H hH ↦ ?_
  rw [interior_Icc] at hH; rw [(hasDerivAt_cramerRate hH.1.ne').deriv]; exact Real.log_neg hH.1 hH.2

/-- `cramerRate` is strictly monotone on `[1, ∞)`. -/
theorem strictMonoOn_cramerRate_Ici : StrictMonoOn cramerRate (Set.Ici (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuous_cramerRate.continuousOn fun H hH ↦ ?_
  rw [interior_Ici] at hH; rw [(hasDerivAt_cramerRate (zero_lt_one.trans hH).ne').deriv]
  exact Real.log_pos hH

/-- Positivity `0 < cramerRate H` for all `0 ≤ H` with `H ≠ 1`. -/
theorem cramerRate_pos_of_ne_one {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≠ 1) : 0 < cramerRate H := by
  rcases lt_trichotomy H 1 with hlt | rfl | hgt
  · rw [← cramerRate_one]; exact strictAntiOn_cramerRate_Icc ⟨hH0, hlt.le⟩ ⟨zero_le_one, le_rfl⟩ hlt
  · exact absurd rfl hH1
  · rw [← cramerRate_one]; exact strictMonoOn_cramerRate_Ici le_rfl hgt.le hgt

/-- For `H ∈ (0, 1)`, `cramerRate H < 1`. -/
theorem cramerRate_lt_one_of_mem_Ioo {H : ℝ} (hH : H ∈ Set.Ioo (0 : ℝ) 1) : cramerRate H < 1 := by
  rw [← cramerRate_zero]
  exact strictAntiOn_cramerRate_Icc ⟨le_rfl, zero_le_one⟩ ⟨hH.1.le, hH.2.le⟩ hH.1

private lemma exists_criticalUpperRoot {c : ℝ} (hc : 0 < c) :
    ∃ H : ℝ, 1 < H ∧ cramerRate H = 1 / c := by
  let B : ℝ := max 2 (Real.exp (1 + 1 / c))
  have hB1 : 1 ≤ B := le_trans (by norm_num) (le_max_left 2 _)
  have hlogB : 1 + 1 / c ≤ Real.log B := by
    rw [← Real.log_exp (1 + 1 / c)]; exact Real.log_le_log (Real.exp_pos _) (le_max_right 2 _)
  have hB_val : 1 / c ≤ cramerRate B := by
    rw [cramerRate_def]; have := mul_le_mul_of_nonneg_left hlogB (by linarith : 0 ≤ B)
    nlinarith [show (0 : ℝ) < 1 / c by positivity]
  obtain ⟨H, hH_mem, hH_eq⟩ := intermediate_value_Icc hB1 continuous_cramerRate.continuousOn
    ⟨by rw [cramerRate_one]; positivity, hB_val⟩
  refine ⟨H, lt_of_le_of_ne hH_mem.1 ?_, hH_eq⟩
  rintro rfl; rw [cramerRate_one] at hH_eq; linarith [show (0 : ℝ) < 1 / c by positivity]

/-- Characteristic upper root $H_*(c) > 1$ of `H * Real.log H - (H - 1) = 1 / c` (`\eqref{Hstar}`)
for `0 < c` (`0` otherwise). -/
def criticalUpperRoot (c : ℝ) : ℝ :=
  if hc : 0 < c then Classical.choose (exists_criticalUpperRoot hc) else 0

/-- For `0 < c`, `1 < criticalUpperRoot c`. -/
theorem one_lt_criticalUpperRoot {c : ℝ} (hc : 0 < c) : 1 < criticalUpperRoot c := by
  simp only [criticalUpperRoot, hc, ↓reduceDIte]
  exact (Classical.choose_spec (exists_criticalUpperRoot hc)).1

/-- For `0 < c`, `cramerRate (criticalUpperRoot c) = 1 / c` (`\eqref{Hstar}`). -/
theorem cramerRate_criticalUpperRoot {c : ℝ} (hc : 0 < c) :
    cramerRate (criticalUpperRoot c) = 1 / c := by
  simp only [criticalUpperRoot, hc, ↓reduceDIte]
  exact (Classical.choose_spec (exists_criticalUpperRoot hc)).2

/-- Uniqueness of `criticalUpperRoot c` on `(1, ∞)`. -/
theorem eq_criticalUpperRoot_of_cramerRate_eq {c H : ℝ} (hc : 0 < c) (hH : 1 < H)
    (heq : cramerRate H = 1 / c) : H = criticalUpperRoot c :=
  strictMonoOn_cramerRate_Ici.injOn hH.le (one_lt_criticalUpperRoot hc).le
    (heq.trans (cramerRate_criticalUpperRoot hc).symm)

/-- `criticalUpperRoot` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_criticalUpperRoot : StrictAntiOn criticalUpperRoot (Set.Ioi (0 : ℝ)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hrate : cramerRate (criticalUpperRoot c₂) < cramerRate (criticalUpperRoot c₁) := by
    rw [cramerRate_criticalUpperRoot hc₂, cramerRate_criticalUpperRoot hc₁]
    exact one_div_lt_one_div_of_lt hc₁ hlt
  exact lt_of_not_ge fun hge ↦ not_lt_of_ge (strictMonoOn_cramerRate_Ici.monotoneOn
    (one_lt_criticalUpperRoot hc₁).le (one_lt_criticalUpperRoot hc₂).le hge) hrate

/-- `criticalUpperRoot` is continuous on `(0, ∞)`. -/
theorem continuousOn_criticalUpperRoot : ContinuousOn criticalUpperRoot (Set.Ioi (0 : ℝ)) := by
  intro c₀ hc₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let H₀ := criticalUpperRoot c₀; have hH₀ : 1 < H₀ := one_lt_criticalUpperRoot hc₀
  let Hm : ℝ := max ((1 + H₀) / 2) (H₀ - ε / 2); let Hp : ℝ := H₀ + ε / 2
  have hHm1 : 1 < Hm := lt_max_of_lt_left (by linarith)
  have hHmH₀ : Hm < H₀ := max_lt (by linarith) (by linarith)
  have hHp1 : 1 < Hp := by dsimp only [Hp]; linarith
  have hrm : 0 < cramerRate Hm := cramerRate_pos_of_ne_one (by linarith) hHm1.ne'
  have hrm0 : cramerRate Hm < cramerRate H₀ := strictMonoOn_cramerRate_Ici hHm1.le hH₀.le hHmH₀
  have hr0p : cramerRate H₀ < cramerRate Hp :=
    strictMonoOn_cramerRate_Ici hH₀.le hHp1.le (by dsimp only [Hp]; linarith)
  let cp : ℝ := (cramerRate Hm)⁻¹; let cm : ℝ := (cramerRate Hp)⁻¹
  have hcp : 0 < cp := inv_pos.mpr hrm
  have hcm : 0 < cm := inv_pos.mpr (hrm.trans (hrm0.trans hr0p))
  have hc₀_eq : c₀ = (cramerRate H₀)⁻¹ := by
    dsimp only [H₀]; rw [cramerRate_criticalUpperRoot hc₀, one_div, inv_inv]
  have hcm0 : cm < c₀ := hc₀_eq ▸ inv_strictAnti₀ (hrm.trans hrm0) hr0p
  have h0cp : c₀ < cp := hc₀_eq ▸ inv_strictAnti₀ hrm hrm0
  have hHm_eq : Hm = criticalUpperRoot cp :=
    eq_criticalUpperRoot_of_cramerRate_eq hcp hHm1 (by simp [cp])
  have hHp_eq : Hp = criticalUpperRoot cm :=
    eq_criticalUpperRoot_of_cramerRate_eq hcm hHp1 (by simp [cm])
  refine ⟨min (c₀ - cm) (cp - c₀), lt_min (by linarith) (by linarith), fun c hc hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hgt : H₀ - ε < criticalUpperRoot c :=
    (lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans (hHm_eq ▸
      strictAntiOn_criticalUpperRoot hc hcp (by linarith [min_le_right (c₀ - cm) (cp - c₀)]))
  have hlt : criticalUpperRoot c < H₀ + ε :=
    ((strictAntiOn_criticalUpperRoot hcm hc
      (by linarith [min_le_left (c₀ - cm) (cp - c₀)])).trans_eq hHp_eq.symm).trans
      (by dsimp only [Hp]; linarith)
  exact ⟨by linarith, by linarith⟩

private lemma exists_criticalLowerRoot {c : ℝ} (hc : 1 < c) :
    ∃ H ∈ Set.Ioo (0 : ℝ) 1, cramerRate H = 1 / c := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨H, hH_mem, hH_eq⟩ := intermediate_value_Icc' zero_le_one
    continuous_cramerRate.continuousOn
    (by rw [cramerRate_one, cramerRate_zero]; exact ⟨by positivity, ((div_lt_one hc0).mpr hc).le⟩)
  refine ⟨H, ⟨lt_of_le_of_ne hH_mem.1 ?_, lt_of_le_of_ne hH_mem.2 ?_⟩, hH_eq⟩
  · rintro rfl; rw [cramerRate_zero] at hH_eq; linarith [((div_lt_one hc0).mpr hc)]
  · rintro rfl; rw [cramerRate_one] at hH_eq; linarith [one_div_pos.mpr hc0]

/-- Characteristic lower root $\widetilde{H}_*(c) \in (0, 1)$ of
`H * Real.log H - (H - 1) = 1 / c` (`\eqref{tHstar}`) for `1 < c` (`0` otherwise). -/
def criticalLowerRoot (c : ℝ) : ℝ :=
  if hc : 1 < c then Classical.choose (exists_criticalLowerRoot hc) else 0

/-- For `1 < c`, `criticalLowerRoot c ∈ Set.Ioo 0 1`. -/
theorem criticalLowerRoot_mem_Ioo {c : ℝ} (hc : 1 < c) :
    criticalLowerRoot c ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [criticalLowerRoot, hc, ↓reduceDIte]
  exact (Classical.choose_spec (exists_criticalLowerRoot hc)).1

/-- For `1 < c`, `cramerRate (criticalLowerRoot c) = 1 / c` (`\eqref{tHstar}`). -/
theorem cramerRate_criticalLowerRoot {c : ℝ} (hc : 1 < c) :
    cramerRate (criticalLowerRoot c) = 1 / c := by
  simp only [criticalLowerRoot, hc, ↓reduceDIte]
  exact (Classical.choose_spec (exists_criticalLowerRoot hc)).2

/-- Uniqueness of `criticalLowerRoot c` on `(0, 1)`. -/
theorem eq_criticalLowerRoot_of_cramerRate_eq {c H : ℝ} (hc : 1 < c) (hH : H ∈ Set.Ioo (0 : ℝ) 1)
    (heq : cramerRate H = 1 / c) : H = criticalLowerRoot c :=
  strictAntiOn_cramerRate_Icc.injOn ⟨hH.1.le, hH.2.le⟩
    ⟨(criticalLowerRoot_mem_Ioo hc).1.le, (criticalLowerRoot_mem_Ioo hc).2.le⟩
    (heq.trans (cramerRate_criticalLowerRoot hc).symm)

/-- For `0 < c ≤ 1`, `\eqref{tHstar}` has no solution in `(0, 1)`. -/
theorem not_exists_cramerRate_eq_of_le_one {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ¬ ∃ H ∈ Set.Ioo (0 : ℝ) 1, cramerRate H = 1 / c := by
  rintro ⟨H, hH, heq⟩; linarith [cramerRate_lt_one_of_mem_Ioo hH, (one_le_div hc0).mpr hc1]

/-- `criticalLowerRoot` is strictly monotone on `(1, ∞)`. -/
theorem strictMonoOn_criticalLowerRoot : StrictMonoOn criticalLowerRoot (Set.Ioi (1 : ℝ)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h1 := criticalLowerRoot_mem_Ioo hc₁; have h2 := criticalLowerRoot_mem_Ioo hc₂
  have hrate : cramerRate (criticalLowerRoot c₂) < cramerRate (criticalLowerRoot c₁) := by
    rw [cramerRate_criticalLowerRoot hc₂, cramerRate_criticalLowerRoot hc₁]
    exact one_div_lt_one_div_of_lt (zero_lt_one.trans hc₁) hlt
  exact lt_of_not_ge fun hge ↦ not_lt_of_ge
    (strictAntiOn_cramerRate_Icc.antitoneOn ⟨h2.1.le, h2.2.le⟩ ⟨h1.1.le, h1.2.le⟩ hge) hrate

/-- `criticalLowerRoot` is continuous on `(1, ∞)`. -/
theorem continuousOn_criticalLowerRoot : ContinuousOn criticalLowerRoot (Set.Ioi (1 : ℝ)) := by
  intro c₀ hc₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let H₀ := criticalLowerRoot c₀; have hH₀ := criticalLowerRoot_mem_Ioo hc₀
  let Hm : ℝ := max (H₀ / 2) (H₀ - ε / 2); let Hp : ℝ := min ((1 + H₀) / 2) (H₀ + ε / 2)
  have hHm0 : 0 < Hm := lt_max_of_lt_left (by linarith [hH₀.1])
  have hHmH₀ : Hm < H₀ := max_lt (by linarith [hH₀.1]) (by linarith)
  have hH₀Hp : H₀ < Hp := lt_min (by linarith [hH₀.2]) (by linarith)
  have hHp1 : Hp < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hH₀.2])
  have hrp : 0 < cramerRate Hp := cramerRate_pos_of_ne_one (by linarith) hHp1.ne
  have hrp0 : cramerRate Hp < cramerRate H₀ :=
    strictAntiOn_cramerRate_Icc ⟨hH₀.1.le, hH₀.2.le⟩ ⟨by linarith, hHp1.le⟩ hH₀Hp
  have hr0m : cramerRate H₀ < cramerRate Hm :=
    strictAntiOn_cramerRate_Icc ⟨hHm0.le, by linarith⟩ ⟨hH₀.1.le, hH₀.2.le⟩ hHmH₀
  let cm : ℝ := (cramerRate Hm)⁻¹; let cp : ℝ := (cramerRate Hp)⁻¹
  have hcm : 1 < cm := (one_lt_inv₀ (hrp.trans (hrp0.trans hr0m))).mpr
    (cramerRate_lt_one_of_mem_Ioo ⟨hHm0, by linarith⟩)
  have hc₀_eq : c₀ = (cramerRate H₀)⁻¹ := by
    dsimp only [H₀]; rw [cramerRate_criticalLowerRoot hc₀, one_div, inv_inv]
  have hcm0 : cm < c₀ := hc₀_eq ▸ inv_strictAnti₀ (hrp.trans hrp0) hr0m
  have h0cp : c₀ < cp := hc₀_eq ▸ inv_strictAnti₀ hrp hrp0
  have hHm_eq : Hm = criticalLowerRoot cm :=
    eq_criticalLowerRoot_of_cramerRate_eq hcm ⟨hHm0, by linarith⟩ (by simp [cm])
  have hHp_eq : Hp = criticalLowerRoot cp :=
    eq_criticalLowerRoot_of_cramerRate_eq (hcm.trans (hcm0.trans h0cp))
      ⟨by linarith, hHp1⟩ (by simp [cp])
  refine ⟨min (c₀ - cm) (cp - c₀), lt_min (by linarith) (by linarith), fun c hc hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hgt : H₀ - ε < criticalLowerRoot c :=
    (lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans (hHm_eq ▸
      strictMonoOn_criticalLowerRoot hcm hc (by linarith [min_le_left (c₀ - cm) (cp - c₀)]))
  have hlt : criticalLowerRoot c < H₀ + ε :=
    ((strictMonoOn_criticalLowerRoot hc (hcm.trans (hcm0.trans h0cp))
      (by linarith [min_le_right (c₀ - cm) (cp - c₀)])).trans_eq hHp_eq.symm).trans
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  exact ⟨by linarith, by linarith⟩

end CriticalRoots

/-! ### Critical-zone row-extrema and Theorem 2 -/

section CriticalRegime

private lemma tendsto_log_natCast_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_div_log_of_eventually_sandwich (f : ℕ → ℝ) (L : ℝ)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, L - ε ≤ f n)
    (hhi : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ L + ε) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlo (ε / 2) (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hhi (ε / 2) (by linarith))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_of_max_le_left hn); have h2 := hN₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_log_self_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
  filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1] with n hlog1
  exact (div_self (by linarith)).symm

private lemma tendsto_exp_neg_mul_log_div_zero {δ γ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-δ * Real.log (n : ℝ)) / γ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ -δ * Real.log (n : ℝ)) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -δ < 0) tendsto_log_natCast_atTop
  simpa using (Real.tendsto_exp_atBot.comp h1).div_const γ

private lemma eventually_integral_prefixSup_le_critical {m v : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c))
    (hv_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ v n ∧ v n ≤ n)
    (hv_log : Tendsto (fun n : ℕ ↦ Real.log (v n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ) ≤
        c * criticalUpperRoot c + ε := by
  let H : ℝ := criticalUpperRoot c + ε / (2 * c)
  have hH1 : 1 < H := lt_trans (one_lt_criticalUpperRoot hc)
    (by dsimp only [H]; linarith [div_pos hε (by positivity : 0 < 2 * c)])
  have hH_gt : criticalUpperRoot c < H := by
    dsimp only [H]; linarith [show 0 < ε / (2 * c) by positivity]
  have hβ_gt1 : 1 < c * cramerRate H := by
    have hrate := strictMonoOn_cramerRate_Ici (one_lt_criticalUpperRoot hc).le hH1.le hH_gt
    rw [cramerRate_criticalUpperRoot hc] at hrate
    calc 1 = c * (1 / c) := by field_simp [hc.ne']
      _ < c * cramerRate H := mul_lt_mul_of_pos_left hrate hc
  let δ : ℝ := (c * cramerRate H - 1) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hγ : 0 < Real.log H := Real.log_pos hH1
  have hmp_err : Tendsto (fun n : ℕ ↦
      ((m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ) - c) * (H - 1)) atTop (𝓝 0) := by
    simpa using (hmp.sub (tendsto_const_nhds (x := c))).mul_const (H - 1)
  filter_upwards [eventually_ge_atTop 2, tendsto_log_natCast_atTop.eventually_ge_atTop 1, hv_bounds,
    (tendsto_order.mp hv_log).2 (1 + δ / 2) (by linarith),
    (tendsto_order.mp hmp_err).2 (δ / 2) (by linarith),
    (tendsto_order.mp (tendsto_exp_neg_mul_log_div_zero (γ := Real.log H) hδ)).2
      (ε / 2) (by linarith)]
    with n hn hlog1 hvn hvl hmp_e hexp_e
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hvn_pos : (0 : ℝ) < (v n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne := fin_univ_nonempty hvn.1; let t : ℝ := c * H * Real.log (n : ℝ)
  have htail (u : ℝ) (_hu : 0 < u) :
      (multinomialMatrixMeasure (m n) n).real {X | t + u ≤ (prefixSup n (v n) X : ℝ)} ≤
        Real.exp (-δ * Real.log (n : ℝ)) * Real.exp (-Real.log H * u) := by
    rw [show {X : Fin n → Fin n → ℕ | t + u ≤ (prefixSup n (v n) X : ℝ)} =
        {X | t + u ≤ Finset.univ.sup' hne
          (fun j : Fin (v n) ↦ (X ⟨0, by omega⟩ ⟨j.1, lt_of_lt_of_le j.2 hvn.2⟩ : ℝ))} by
      ext X
      simp only [Set.mem_ofPred_eq, prefixSup_eq_finset_sup' hvn.1 hvn.2, cast_finset_sup_nat]]
    have hbin := binomial_real_ge_le_exp_poisson (m n) (matrixCellProb n) hγ.le (t + u)
    rw [Real.exp_log (by linarith)] at hbin
    calc (multinomialMatrixMeasure (m n) n).real
          {X | t + u ≤ Finset.univ.sup' hne
            (fun j : Fin (v n) ↦ (X ⟨0, by omega⟩ ⟨j.1, lt_of_lt_of_le j.2 hvn.2⟩ : ℝ))}
        ≤ (v n : ℝ) * Bin(m n, matrixCellProb n).real {k : ℕ | t + u ≤ (k : ℝ)} :=
          measureReal_sup'_ge_le_mul_binomial hne
            (fun j ↦ hasLaw_eval_multinomialMatrixMeasure (m n) ⟨0, by omega⟩
              ⟨j.1, lt_of_lt_of_le j.2 hvn.2⟩) (t + u)
      _ ≤ (v n : ℝ) *
            Real.exp ((m n : ℝ) * (matrixCellProb n : ℝ) * (H - 1) - Real.log H * (t + u)) :=
          mul_le_mul_of_nonneg_left hbin hvn_pos.le
      _ ≤ Real.exp (-δ * Real.log (n : ℝ)) * Real.exp (-Real.log H * u) := by
          conv_lhs => rw [← Real.exp_log hvn_pos]
          rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hid : (m n : ℝ) * (matrixCellProb n : ℝ) * (H - 1) - Real.log H * t =
              (((m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ) - c) * (H - 1) -
                c * cramerRate H) * Real.log (n : ℝ) := by
            dsimp only [t]; rw [cramerRate_def]; field_simp [hlog_pos.ne']; ring
          have hvl' := (div_le_iff₀ hlog_pos).mp hvl.le
          dsimp only [δ] at hvl' hmp_e ⊢; nlinarith [hlog_pos]
  have hint := integral_le_add_div_of_tail_le_exp (integrable_multinomialMatrixMeasure (m n) n _)
    (Real.exp_pos _).le hγ htail
  have hdiv1 : (Real.exp (-δ * Real.log (n : ℝ)) / Real.log H) / Real.log (n : ℝ) ≤
      Real.exp (-δ * Real.log (n : ℝ)) / Real.log H := div_le_self (by positivity) hlog1
  have hdiv :
      (∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ) ≤
        c * H + Real.exp (-δ * Real.log (n : ℝ)) / Real.log H := by
    calc (∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ)
        ≤ (t + Real.exp (-δ * Real.log (n : ℝ)) / Real.log H) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hint hlog_pos.le
      _ = c * H + (Real.exp (-δ * Real.log (n : ℝ)) / Real.log H) / Real.log (n : ℝ) := by
          dsimp only [t]; field_simp [hlog_pos.ne']
      _ ≤ c * H + Real.exp (-δ * Real.log (n : ℝ)) / Real.log H := by linarith
  have hcH : c * H = c * criticalUpperRoot c + ε / 2 := by dsimp only [H]; field_simp [hc.ne']
  linarith

private lemma eventually_sub_le_integral_prefixInf_critical {m v : ℕ → ℕ} {c : ℝ} (hc : 1 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c))
    (hv_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ v n ∧ v n ≤ n)
    (hv_log : Tendsto (fun n : ℕ ↦ Real.log (v n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      c * criticalLowerRoot c - ε ≤
        (∫ X, (prefixInf n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ) := by
  have hc0 : 0 < c := zero_lt_one.trans hc; have hH₀ := criticalLowerRoot_mem_Ioo hc
  let H : ℝ := max (criticalLowerRoot c / 2) (criticalLowerRoot c - ε / (2 * c))
  have hH_pos : 0 < H := lt_max_of_lt_left (by linarith [hH₀.1])
  have hH_lt : H < criticalLowerRoot c :=
    max_lt (by linarith [hH₀.1]) (by linarith [show 0 < ε / (2 * c) by positivity])
  have hH_lt1 : H < 1 := hH_lt.trans hH₀.2
  have hβ_gt1 : 1 < c * cramerRate H := by
    have hrate := strictAntiOn_cramerRate_Icc ⟨hH_pos.le, hH_lt1.le⟩ ⟨hH₀.1.le, hH₀.2.le⟩ hH_lt
    rw [cramerRate_criticalLowerRoot hc] at hrate
    calc 1 = c * (1 / c) := by field_simp [hc0.ne']
      _ < c * cramerRate H := mul_lt_mul_of_pos_left hrate hc0
  let δ : ℝ := (c * cramerRate H - 1) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let γ : ℝ := -Real.log H; have hγ : 0 < γ := neg_pos.mpr (Real.log_neg hH_pos hH_lt1)
  have hmp_err : Tendsto (fun n : ℕ ↦
      ((m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ) - c) * (H - 1)) atTop (𝓝 0) := by
    simpa using (hmp.sub (tendsto_const_nhds (x := c))).mul_const (H - 1)
  filter_upwards [eventually_ge_atTop 2, tendsto_log_natCast_atTop.eventually_ge_atTop 1, hv_bounds,
    (tendsto_order.mp hv_log).2 (1 + δ / 2) (by linarith),
    (tendsto_order.mp hmp_err).2 (δ / 2) (by linarith),
    (tendsto_order.mp (tendsto_exp_neg_mul_log_div_zero (γ := γ) hδ)).2 (ε / 2) (by linarith)]
    with n hn hlog1 hvn hvl hmp_e hexp_e
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hvn_pos : (0 : ℝ) < (v n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne := fin_univ_nonempty hvn.1; let t : ℝ := -(c * H * Real.log (n : ℝ))
  have htail (u : ℝ) (_hu : 0 < u) :
      (multinomialMatrixMeasure (m n) n).real {X | t + u ≤ -(prefixInf n (v n) X : ℝ)} ≤
        Real.exp (-δ * Real.log (n : ℝ)) * Real.exp (-γ * u) := by
    rw [show {X : Fin n → Fin n → ℕ | t + u ≤ -(prefixInf n (v n) X : ℝ)} =
        {X | Finset.univ.inf' hne
          (fun j : Fin (v n) ↦
            (X ⟨0, by omega⟩ ⟨j.1, lt_of_lt_of_le j.2 hvn.2⟩ : ℝ)) ≤ -t - u} by
      ext X
      simp only [Set.mem_ofPred_eq, prefixInf_eq_finset_inf' hvn.1 hvn.2, cast_finset_inf_nat]
      constructor <;> intro h <;> linarith]
    have hbin := binomial_real_le_le_exp_poisson (m n) (matrixCellProb n) hγ.le (-t - u)
    rw [show Real.exp (-γ) = H by simp [γ, Real.exp_log hH_pos]] at hbin
    calc (multinomialMatrixMeasure (m n) n).real
          {X | Finset.univ.inf' hne
            (fun j : Fin (v n) ↦
              (X ⟨0, by omega⟩ ⟨j.1, lt_of_lt_of_le j.2 hvn.2⟩ : ℝ)) ≤ -t - u}
        ≤ (v n : ℝ) * Bin(m n, matrixCellProb n).real {k : ℕ | (k : ℝ) ≤ -t - u} :=
          measureReal_inf'_le_le_mul_binomial hne
            (fun j ↦ hasLaw_eval_multinomialMatrixMeasure (m n) ⟨0, by omega⟩
              ⟨j.1, lt_of_lt_of_le j.2 hvn.2⟩) (-t - u)
      _ ≤ (v n : ℝ) *
            Real.exp ((m n : ℝ) * (matrixCellProb n : ℝ) * (H - 1) + γ * (-t - u)) :=
          mul_le_mul_of_nonneg_left hbin hvn_pos.le
      _ ≤ Real.exp (-δ * Real.log (n : ℝ)) * Real.exp (-γ * u) := by
          conv_lhs => rw [← Real.exp_log hvn_pos]
          rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hid : (m n : ℝ) * (matrixCellProb n : ℝ) * (H - 1) + γ * (-t - u) =
              (((m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ) - c) * (H - 1) -
                c * cramerRate H) * Real.log (n : ℝ) + (-γ * u) := by
            dsimp only [t, γ]; rw [cramerRate_def]; field_simp [hlog_pos.ne']; ring
          have hvl' := (div_le_iff₀ hlog_pos).mp hvl.le
          dsimp only [δ] at hvl' hmp_e ⊢; nlinarith [hlog_pos]
  have hint := integral_le_add_div_of_tail_le_exp
    (integrable_multinomialMatrixMeasure (m n) n fun X ↦ -(prefixInf n (v n) X : ℝ))
    (Real.exp_pos _).le hγ htail
  rw [integral_neg] at hint
  have hdiv1 : (Real.exp (-δ * Real.log (n : ℝ)) / γ) / Real.log (n : ℝ) ≤
      Real.exp (-δ * Real.log (n : ℝ)) / γ := div_le_self (by positivity) hlog1
  have hdiv : c * H - Real.exp (-δ * Real.log (n : ℝ)) / γ ≤
      (∫ X, (prefixInf n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ) := by
    calc c * H - Real.exp (-δ * Real.log (n : ℝ)) / γ
        ≤ c * H - (Real.exp (-δ * Real.log (n : ℝ)) / γ) / Real.log (n : ℝ) := by linarith
      _ = (-t - Real.exp (-δ * Real.log (n : ℝ)) / γ) / Real.log (n : ℝ) := by
          dsimp only [t]; field_simp [hlog_pos.ne']
      _ ≤ (∫ X, (prefixInf n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  have hcH : c * criticalLowerRoot c - ε / 2 ≤ c * H := by
    have := mul_le_mul_of_nonneg_left (le_max_right (criticalLowerRoot c / 2)
      (criticalLowerRoot c - ε / (2 * c))) hc0.le
    calc c * criticalLowerRoot c - ε / 2 = c * (criticalLowerRoot c - ε / (2 * c)) := by
          field_simp [hc0.ne']
      _ ≤ c * H := this
  linarith

private lemma poissonPmf_ge_of_one_le {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    (1 / (Real.exp 1 * (k : ℝ))) * Real.exp (-lam * cramerRate ((k : ℝ) / lam)) ≤
      poissonPmf lam k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [poissonPmf_def]
  have hpow : ((k : ℝ) / Real.exp 1) ^ k = Real.exp ((k : ℝ) * (Real.log (k : ℝ) - 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
      Real.log_div hk_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]; ring_nf
  have hlampow : lam ^ k = Real.exp ((k : ℝ) * Real.log lam) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlam]; ring_nf
  calc (1 / (Real.exp 1 * (k : ℝ))) * Real.exp (-lam * cramerRate ((k : ℝ) / lam))
      = Real.exp (-lam) * Real.exp ((k : ℝ) * Real.log lam) /
          (Real.exp 1 * (k : ℝ) * Real.exp ((k : ℝ) * (Real.log (k : ℝ) - 1))) := by
        have hexp_eq : -lam * cramerRate ((k : ℝ) / lam) =
            -lam + (k : ℝ) * Real.log lam - (k : ℝ) * (Real.log (k : ℝ) - 1) := by
          rw [cramerRate_def, Real.log_div hk_pos.ne' hlam.ne']; field_simp [hlam.ne']; ring
        rw [hexp_eq, Real.exp_sub, Real.exp_add]; ring
    _ = Real.exp (-lam) * lam ^ k /
          (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by rw [← hlampow, ← hpow]
    _ ≤ Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
          (factorial_le_exp_mul_self_mul_pow_div_exp hk)

/-- Shared Step 1 + Step 2 critical-zone lower bound on `Bin(m_n, p_n).real {k_n}`. -/
private lemma eventually_exp_neg_le_binomial_real_singleton_critical {m k : ℕ → ℕ} {c H δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c))
    (hk1 : ∀ᶠ n : ℕ in atTop, 1 ≤ k n)
    (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (c * H))) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c * cramerRate H + δ) * Real.log (n : ℝ)) ≤
        Bin(m n, matrixCellProb n).real {k n} := by
  let lam : ℕ → ℝ := fun n ↦ (m n : ℝ) * (matrixCellProb n : ℝ)
  have hlog_top := tendsto_log_natCast_atTop; have hplog := tendsto_matrixCellProb_mul_log_zero
  have hp2m : Tendsto (fun n : ℕ ↦ (matrixCellProb n : ℝ) ^ 2 * (m n : ℝ)) atTop (𝓝 0) := by
    refine (by simpa using hmp.mul hplog : Tendsto (fun n : ℕ ↦
      ((m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) *
        ((matrixCellProb n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0)).congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
    field_simp [hlog_ne]
  have hpk : Tendsto (fun n : ℕ ↦ (matrixCellProb n : ℝ) * (k n : ℝ)) atTop (𝓝 0) := by
    refine (by simpa using hk_lim.mul hplog : Tendsto (fun n : ℕ ↦
      ((k n : ℝ) / Real.log (n : ℝ)) * ((matrixCellProb n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 0)).congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
    field_simp [hlog_ne]
  have hk2m : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ 2) / (m n : ℝ)) atTop (𝓝 0) := by
    refine (by simpa using ((hk_lim.pow 2).div hmp hc.ne').mul hplog : Tendsto (fun n : ℕ ↦
      (((k n : ℝ) / Real.log (n : ℝ)) ^ 2 /
        ((m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ))) *
        ((matrixCellProb n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hlog_top.eventually_ge_atTop 1,
      (tendsto_order.mp hmp).1 (c / 2) (by linarith)] with n hn hlog1 hmp_lo
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmp_pos : 0 < (m n : ℝ) * (matrixCellProb n : ℝ) :=
      (div_pos_iff_of_pos_right hlog_pos).mp (by linarith [hc])
    have hm_ne : (m n : ℝ) ≠ 0 := (pos_of_mul_pos_left hmp_pos (matrixCellProb_pos hn).le).ne'
    rw [coe_matrixCellProb_of_one_le hn]; field_simp [hlog_pos.ne', hnr_pos.ne', hm_ne]
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (m n : ℝ) * (matrixCellProb n : ℝ) ∨ k n = 0 := by
    filter_upwards [hlog_top.eventually_ge_atTop 1,
      (tendsto_order.mp hmp).1 (c / 2) (by linarith)] with n hlog1 hmp_lo
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    exact Or.inl ((div_pos_iff_of_pos_right hlog_pos).mp (by linarith [hc]))
  have hratio := tendsto_binomial_real_singleton_div_poissonPmf hp2m hpk hk2m hpos
  have hr_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / lam n) atTop (𝓝 H) := by
    have h0 := hk_lim.div hmp hc.ne'; rw [mul_div_cancel_left₀ H hc.ne'] at h0
    refine h0.congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
    dsimp only [Pi.div_apply, lam]; field_simp [hlog_ne]
  have hrate_lim := hmp.mul (continuous_cramerRate.continuousAt.tendsto.comp hr_lim)
  have hpoly : Tendsto (fun n : ℕ ↦ (2 * Real.exp 1 * (k n : ℝ)) / (n : ℝ) ^ (δ / 2))
      atTop (𝓝 0) := by
    have hlog_pow : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (δ / 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (isLittleO_log_rpow_atTop (by positivity : 0 < δ / 2)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
    refine (by simpa using (hk_lim.mul hlog_pow).const_mul (2 * Real.exp 1) :
      Tendsto (fun n : ℕ ↦ (2 * Real.exp 1) * (((k n : ℝ) / Real.log (n : ℝ)) *
        (Real.log (n : ℝ) / (n : ℝ) ^ (δ / 2)))) atTop (𝓝 0)).congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
    field_simp [hlog_ne]
  filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1, hk1,
    (tendsto_order.mp hmp).1 (c / 2) (by linarith),
    (tendsto_order.mp hratio).1 (1 / 2) (by norm_num),
    (tendsto_order.mp hrate_lim).2 (c * cramerRate H + δ / 2) (by linarith),
    (tendsto_order.mp hpoly).2 1 zero_lt_one]
    with n hn hlog1 hk1_n hmp_lo hr_gt hrate_hi hpoly_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam n := (div_pos_iff_of_pos_right hlog_pos).mp (by linarith)
  have h2ek_le : 2 * Real.exp 1 * (k n : ℝ) ≤ Real.exp ((δ / 2) * Real.log (n : ℝ)) := by
    have h1 := ((div_le_iff₀ (Real.rpow_pos_of_pos hnr_pos _)).mp hpoly_lt.le).trans_eq (one_mul _)
    rwa [Real.rpow_def_of_pos hnr_pos, mul_comm (Real.log (n : ℝ))] at h1
  have hrate_bound : lam n * cramerRate ((k n : ℝ) / lam n) ≤
      (c * cramerRate H + δ / 2) * Real.log (n : ℝ) := by
    have h1 := hrate_hi.le; rw [div_mul_eq_mul_div] at h1; exact (div_le_iff₀ hlog_pos).mp h1
  calc Real.exp (-(c * cramerRate H + δ) * Real.log (n : ℝ))
      = Real.exp (-((δ / 2) * Real.log (n : ℝ))) *
          Real.exp (-((c * cramerRate H + δ / 2) * Real.log (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (1 / (2 * Real.exp 1 * (k n : ℝ))) *
          Real.exp (-lam n * cramerRate ((k n : ℝ) / lam n)) := by
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h2ek_le
    _ = (1 / 2) * ((1 / (Real.exp 1 * (k n : ℝ))) *
          Real.exp (-lam n * cramerRate ((k n : ℝ) / lam n))) := by ring
    _ ≤ (1 / 2) * poissonPmf (lam n) (k n) :=
        mul_le_mul_of_nonneg_left (poissonPmf_ge_of_one_le hlam_pos hk1_n) (by norm_num)
    _ ≤ Bin(m n, matrixCellProb n).real {k n} :=
        (le_div_iff₀ (poissonPmf_pos (Or.inl hlam_pos))).mp hr_gt.le

private lemma exp_half_delta_le_mul_of_log_ge {logn rate δ v_r p_tail : ℝ}
    (hv_pos : 0 < v_r) (hδ : δ = (1 - rate) / 2)
    (hlogv : (1 - δ / 2) * logn ≤ Real.log v_r)
    (htail : Real.exp (-(rate + δ) * logn) ≤ p_tail) :
    Real.exp ((δ / 2) * logn) ≤ v_r * p_tail := by
  calc Real.exp ((δ / 2) * logn)
      ≤ Real.exp (Real.log v_r + -(rate + δ) * logn) := by
        refine Real.exp_le_exp.mpr ?_; rw [hδ] at hlogv ⊢; nlinarith
    _ = v_r * Real.exp (-(rate + δ) * logn) := by rw [Real.exp_add, Real.exp_log hv_pos]
    _ ≤ v_r * p_tail := mul_le_mul_of_nonneg_left htail hv_pos.le

private lemma tendsto_floor_mul_div_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (⌊a * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log (n : ℝ)) atTop (𝓝 a) := by
  have hlog_top := tendsto_log_natCast_atTop
  have h_lo : Tendsto (fun n : ℕ ↦ a - 1 / Real.log (n : ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlt := Nat.sub_one_lt_floor (a * Real.log (n : ℝ))
    calc a - 1 / Real.log (n : ℝ) = (a * Real.log (n : ℝ) - 1) / Real.log (n : ℝ) := by
          field_simp [hlog_pos.ne']
      _ ≤ (⌊a * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlt.le hlog_pos.le
  · filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
    exact (div_le_iff₀ (by linarith)).mpr (Nat.floor_le (by positivity))

private lemma eventually_sub_le_integral_prefixSup_critical {m v : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c))
    (hv_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ v n ∧ v n ≤ n)
    (hv_log : Tendsto (fun n : ℕ ↦ Real.log (v n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      c * criticalUpperRoot c - ε ≤
        (∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ) := by
  have hH₀ := one_lt_criticalUpperRoot hc
  let H : ℝ := max ((1 + criticalUpperRoot c) / 2) (criticalUpperRoot c - ε / (2 * c))
  have hH1 : 1 < H := lt_max_of_lt_left (by linarith)
  have hH_lt : H < criticalUpperRoot c :=
    max_lt (by linarith) (by linarith [show 0 < ε / (2 * c) by positivity])
  have hβ_lt1 : c * cramerRate H < 1 := by
    have hrate := strictMonoOn_cramerRate_Ici hH1.le hH₀.le hH_lt
    rw [cramerRate_criticalUpperRoot hc] at hrate
    calc c * cramerRate H < c * (1 / c) := mul_lt_mul_of_pos_left hrate hc
      _ = 1 := by field_simp [hc.ne']
  let δ : ℝ := (1 - c * cramerRate H) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let k : ℕ → ℕ := fun n ↦ ⌊c * H * Real.log (n : ℝ)⌋₊ + 1
  have hlog_top := tendsto_log_natCast_atTop
  have hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (c * H)) := by
    have h0 : Tendsto (fun n : ℕ ↦
        (⌊c * H * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log (n : ℝ) + 1 / Real.log (n : ℝ))
        atTop (𝓝 (c * H)) := by
      simpa using (tendsto_floor_mul_div_log (by positivity : 0 < c * H)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top)
    refine h0.congr fun n ↦ ?_; dsimp only [k]; push_cast; ring
  have hbin_lo := eventually_exp_neg_le_binomial_real_singleton_critical hc hδ
    hmp (Eventually.of_forall fun _ ↦ by dsimp only [k]; omega) hk_lim
  have h1_ratio : (c * criticalUpperRoot c - ε) / (c * H) < 1 := by
    rw [div_lt_one (by positivity)]
    have := mul_le_mul_of_nonneg_left
      (le_max_right ((1 + criticalUpperRoot c) / 2) (criticalUpperRoot c - ε / (2 * c))) hc.le
    calc c * criticalUpperRoot c - ε < c * criticalUpperRoot c - ε / 2 := by linarith
      _ = c * (criticalUpperRoot c - ε / (2 * c)) := by field_simp [hc.ne']
      _ ≤ c * H := this
  let η_thr : ℝ := max 0 ((c * criticalUpperRoot c - ε) / (c * H))
  have hη_lt1 : η_thr < 1 := max_lt zero_lt_one h1_ratio
  have hexp_v : Tendsto (fun n : ℕ ↦
      Real.exp (-Real.exp ((δ / 2) * Real.log (n : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (by positivity) hlog_top)))
  filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1, hv_bounds,
    (tendsto_order.mp hv_log).1 (1 - δ / 2) (by linarith), hbin_lo,
    (tendsto_order.mp hexp_v).2 (1 - η_thr) (by linarith)]
    with n hn hlog1 hvn hvl hbin_n hexp_n
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hvn_pos : (0 : ℝ) < (v n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne := fin_univ_nonempty hvn.1
  have htk : c * H * Real.log (n : ℝ) ≤ (k n : ℝ) := by
    have := Nat.sub_one_lt_floor (c * H * Real.log (n : ℝ)); dsimp only [k]; push_cast; linarith
  have hsup := le_integral_sup_of_isNegAssociated_binomial hne
    (isNegAssociated_rowPrefix_multinomialMatrixMeasure (m n) (by omega) hvn.2)
    (fun j ↦ hasLaw_eval_multinomialMatrixMeasure (m n) ⟨0, by omega⟩
      ⟨j.1, lt_of_lt_of_le j.2 hvn.2⟩)
    (by positivity : 0 ≤ c * H * Real.log (n : ℝ)) htk
  have hv_prod := exp_half_delta_le_mul_of_log_ge hvn_pos rfl
    ((le_div_iff₀ hlog_pos).mp hvl.le)
    (hbin_n.trans (measureReal_mono (Set.singleton_subset_iff.mpr (Set.self_mem_Ici))))
  have h1sub : η_thr ≤
      1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n))) := by
    have := Real.exp_le_exp.mpr (by linarith :
      -(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n)) ≤
        -Real.exp ((δ / 2) * Real.log (n : ℝ)))
    linarith [hexp_n]
  calc c * criticalUpperRoot c - ε
      = (c * H) * ((c * criticalUpperRoot c - ε) / (c * H)) := by
        field_simp [(by positivity : 0 < c * H).ne']
    _ ≤ (c * H) * η_thr := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    _ ≤ (c * H) * (1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n)))) :=
        mul_le_mul_of_nonneg_left h1sub (by positivity)
    _ = ((c * H * Real.log (n : ℝ)) *
          (1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n))))) /
          Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
    _ ≤ (∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ) := by
        refine div_le_div_of_nonneg_right (hsup.trans_eq ?_) hlog_pos.le
        refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
        dsimp only; rw [prefixSup_eq_finset_sup' hvn.1 hvn.2, cast_finset_sup_nat]

private lemma eventually_integral_prefixInf_le_critical {m v : ℕ → ℕ} {c : ℝ} (hc : 1 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c))
    (hv_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ v n ∧ v n ≤ n)
    (hv_log : Tendsto (fun n : ℕ ↦ Real.log (v n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ X, (prefixInf n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ) ≤
        c * criticalLowerRoot c + ε := by
  have hc0 : 0 < c := zero_lt_one.trans hc; have hH₀ := criticalLowerRoot_mem_Ioo hc
  let H : ℝ := min ((1 + criticalLowerRoot c) / 2) (criticalLowerRoot c + ε / (2 * c))
  have hH_gt : criticalLowerRoot c < H :=
    lt_min (by linarith [hH₀.2]) (by linarith [show 0 < ε / (2 * c) by positivity])
  have hH_pos : 0 < H := hH₀.1.trans hH_gt
  have hH_lt1 : H < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hH₀.2])
  have hβ_lt1 : c * cramerRate H < 1 := by
    have hrate := strictAntiOn_cramerRate_Icc ⟨hH₀.1.le, hH₀.2.le⟩ ⟨hH_pos.le, hH_lt1.le⟩ hH_gt
    rw [cramerRate_criticalLowerRoot hc] at hrate
    calc c * cramerRate H < c * (1 / c) := mul_lt_mul_of_pos_left hrate hc0
      _ = 1 := by field_simp [hc0.ne']
  let δ : ℝ := (1 - c * cramerRate H) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let k : ℕ → ℕ := fun n ↦ ⌊c * H * Real.log (n : ℝ)⌋₊; have hlog_top := tendsto_log_natCast_atTop
  have hk1 : ∀ᶠ n : ℕ in atTop, 1 ≤ k n := by
    filter_upwards [hlog_top.eventually_ge_atTop (1 / (c * H))] with n hlog
    have h1 : (1 : ℝ) ≤ c * H * Real.log (n : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < c * H)).mp hlog; linarith
    exact Nat.le_floor (by exact_mod_cast h1)
  have hbin_lo := eventually_exp_neg_le_binomial_real_singleton_critical hc0 hδ
    hmp hk1 (tendsto_floor_mul_div_log (by positivity : 0 < c * H))
  have hsuper : Tendsto (fun n : ℕ ↦
      (2 * c * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        Real.exp (-Real.exp ((δ / 2) * Real.log (n : ℝ)))) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (6 / δ)
    have hy_top : Tendsto (fun n : ℕ ↦ Real.exp ((δ / 2) * Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (by positivity) hlog_top)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa [Function.comp_def] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp hy_top).const_mul (2 * c) :
        Tendsto (fun n : ℕ ↦ (2 * c) * ((Real.exp ((δ / 2) * Real.log (n : ℝ))) ^ K *
          Real.exp (-Real.exp ((δ / 2) * Real.log (n : ℝ))))) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1] with n hn hlog1
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hnr_pos).trans (by linarith)
    have hpoly_le : (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
        (Real.exp ((δ / 2) * Real.log (n : ℝ))) ^ K := by
      rw [← Real.exp_nat_mul]
      calc (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
        _ = Real.exp (3 * Real.log (n : ℝ)) := by
            rw [mul_comm (3 : ℝ), Real.exp_mul, Real.exp_log hnr_pos]; norm_num
        _ ≤ Real.exp ((K : ℝ) * ((δ / 2) * Real.log (n : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            have hK3 : (3 : ℝ) ≤ (K : ℝ) * (δ / 2) := by
              have := (div_lt_iff₀ hδ).mp hK; linarith
            nlinarith [hlog_pos]
    calc (2 * c * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          Real.exp (-Real.exp ((δ / 2) * Real.log (n : ℝ)))
        = (2 * c) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            Real.exp (-Real.exp ((δ / 2) * Real.log (n : ℝ)))) := by ring
      _ ≤ (2 * c) * ((Real.exp ((δ / 2) * Real.log (n : ℝ))) ^ K *
            Real.exp (-Real.exp ((δ / 2) * Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le) (by positivity)
  filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1, hv_bounds,
    (tendsto_order.mp hv_log).1 (1 - δ / 2) (by linarith),
    (tendsto_order.mp hmp).2 (2 * c) (by linarith), hbin_lo,
    (tendsto_order.mp hsuper).2 (ε / 2) (by linarith)]
    with n hn hlog1 hvn hvl hmp_hi hbin_n hsup_n
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hvn_pos : (0 : ℝ) < (v n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne := fin_univ_nonempty hvn.1
  have hinf := integral_inf_le_of_isNegAssociated_binomial hne
    (isNegAssociated_rowPrefix_multinomialMatrixMeasure (m n) hn1 hvn.2)
    (fun j ↦ hasLaw_eval_multinomialMatrixMeasure (m n) ⟨0, hn1⟩
      ⟨j.1, lt_of_lt_of_le j.2 hvn.2⟩) (k n)
  have hv_prod := exp_half_delta_le_mul_of_log_ge hvn_pos rfl
    ((le_div_iff₀ hlog_pos).mp hvl.le)
    (hbin_n.trans (measureReal_mono (Set.singleton_subset_iff.mpr (Set.self_mem_Iic))))
  have hm_le : (m n : ℝ) ≤ 2 * c * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have h1 := (div_le_iff₀ hlog_pos).mp hmp_hi.le
    rw [coe_matrixCellProb_of_one_le hn1] at h1
    have h2 := (mul_inv_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mp h1
    linarith [show 2 * c * Real.log (n : ℝ) * (n : ℝ) ^ 2 =
      2 * c * (n : ℝ) ^ 2 * Real.log (n : ℝ) by ring]
  have hrem_le : ((m n : ℝ) *
      Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Iic (k n)))) / Real.log (n : ℝ) ≤
      ε / 2 := by
    have hexp_le := Real.exp_le_exp.mpr (by linarith :
      -(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Iic (k n)) ≤
        -Real.exp ((δ / 2) * Real.log (n : ℝ)))
    have hprod_le : (m n : ℝ) *
        Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Iic (k n))) ≤
        (2 * c * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          Real.exp (-Real.exp ((δ / 2) * Real.log (n : ℝ))) :=
      mul_le_mul hm_le hexp_le (Real.exp_pos _).le (by positivity)
    exact (div_le_self (by positivity) hlog1).trans (hprod_le.trans hsup_n.le)
  have hk_div : (k n : ℝ) / Real.log (n : ℝ) ≤ c * criticalLowerRoot c + ε / 2 := by
    have hfl : (k n : ℝ) ≤ c * H * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    calc (k n : ℝ) / Real.log (n : ℝ)
        ≤ (c * H * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hfl hlog_pos.le
      _ = c * H := by field_simp [hlog_pos.ne']
      _ ≤ c * (criticalLowerRoot c + ε / (2 * c)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc0.le
      _ = c * criticalLowerRoot c + ε / 2 := by field_simp [hc0.ne']
  calc (∫ X, (prefixInf n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ)
      ≤ ((k n : ℝ) + (m n : ℝ) *
          Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Iic (k n)))) /
          Real.log (n : ℝ) := by
        refine div_le_div_of_nonneg_right (le_trans ?_ hinf) hlog_pos.le
        refine (integral_congr_ae (Eventually.of_forall fun X ↦ ?_)).le
        rw [prefixInf_eq_finset_inf' hvn.1 hvn.2, cast_finset_inf_nat]
    _ = (k n : ℝ) / Real.log (n : ℝ) +
          ((m n : ℝ) * Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Iic (k n)))) /
            Real.log (n : ℝ) := add_div _ _ _
    _ ≤ c * criticalLowerRoot c + ε := by linarith

/-- **Critical-zone row-prefix maximum asymptotics (`\eqref{Emax_critical}`)**:
for `1 ≤ v n ≤ n` with `log (v n) / log n → 1`, under `m_n p_n / log n → c > 0`,
`E[prefixSup n (v n) X] / log n → c * H_*(c)`. -/
theorem tendsto_integral_prefixSup_div_log_critical_window {m v : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c))
    (hv_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ v n ∧ v n ≤ n)
    (hv_log : Tendsto (fun n : ℕ ↦ Real.log (v n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ))
      atTop (𝓝 (c * criticalUpperRoot c)) :=
  tendsto_div_log_of_eventually_sandwich _ _
    (fun _ hε ↦ eventually_sub_le_integral_prefixSup_critical hc hmp hv_bounds hv_log hε)
    (fun _ hε ↦ eventually_integral_prefixSup_le_critical hc hmp hv_bounds hv_log hε)

/-- **Critical-zone full-row maximum asymptotics (`\eqref{Emax_critical}`)**:
under `m_n p_n / log n → c > 0`, `E[max_j X_{0j}] / log n → c * H_*(c)`. -/
theorem tendsto_integral_prefixSup_div_log_critical {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ))
      atTop (𝓝 (c * criticalUpperRoot c)) :=
  tendsto_integral_prefixSup_div_log_critical_window hc hmp
    ((eventually_ge_atTop 1).mono fun _ hn ↦ ⟨hn, le_rfl⟩) tendsto_log_self_div_log

/-- **Critical-zone row-prefix minimum asymptotics (`\eqref{Emin_critical}`)**:
for `1 ≤ v n ≤ n` with `log (v n) / log n → 1`, under `m_n p_n / log n → c > 1`,
`E[prefixInf n (v n) X] / log n → c * \widetilde{H}_*(c)`. -/
theorem tendsto_integral_prefixInf_div_log_critical_window {m v : ℕ → ℕ} {c : ℝ} (hc : 1 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c))
    (hv_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ v n ∧ v n ≤ n)
    (hv_log : Tendsto (fun n : ℕ ↦ Real.log (v n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (prefixInf n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ))
      atTop (𝓝 (c * criticalLowerRoot c)) :=
  tendsto_div_log_of_eventually_sandwich _ _
    (fun _ hε ↦ eventually_sub_le_integral_prefixInf_critical hc hmp hv_bounds hv_log hε)
    (fun _ hε ↦ eventually_integral_prefixInf_le_critical hc hmp hv_bounds hv_log hε)

/-- **Critical-zone full-row minimum asymptotics (`\eqref{Emin_critical}`)**:
under `m_n p_n / log n → c > 1`, `E[min_j X_{0j}] / log n → c * \widetilde{H}_*(c)`. -/
theorem tendsto_integral_prefixInf_div_log_critical {m : ℕ → ℕ} {c : ℝ} (hc : 1 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (prefixInf n n X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ))
      atTop (𝓝 (c * criticalLowerRoot c)) :=
  tendsto_integral_prefixInf_div_log_critical_window hc hmp
    ((eventually_ge_atTop 1).mono fun _ hn ↦ ⟨hn, le_rfl⟩) tendsto_log_self_div_log

/-- **Theorem 2 (, maximum)**: under `m_n p_n / log n → c` with `0 < c`,
`E[max_σ ∑_i X_{i, σ(i)}] / (c * H_*(c) * n * log n) → 1`. -/
theorem tendsto_integral_maxAssignment_div_critical {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
        (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
  have hH₀ := one_lt_criticalUpperRoot hc
  have hcH_pos : 0 < c * criticalUpperRoot c := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := min (1 / 2) (ε / 4); have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let v₀ : ℕ → ℕ := fun n ↦ ⌊η * (n : ℝ)⌋₊; have hv₀_bounds := eventually_floor_mul_bounds hη0 hη1
  have hrow_lim := tendsto_integral_prefixSup_div_log_critical hc hmp
  have hwin_lim := tendsto_integral_prefixSup_div_log_critical_window hc hmp hv₀_bounds
    (tendsto_log_floor_mul_div_log hη0)
  have h_win_thr : c * criticalUpperRoot c * (1 - η) < c * criticalUpperRoot c := by
    simpa using mul_lt_mul_of_pos_left (by linarith : 1 - η < 1) hcH_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_and.mpr ⟨eventually_ge_atTop 2,
    eventually_and.mpr ⟨tendsto_log_natCast_atTop.eventually_ge_atTop 1,
    eventually_and.mpr ⟨hv₀_bounds,
    eventually_and.mpr ⟨(tendsto_order.mp hrow_lim).2 (c * criticalUpperRoot c * (1 + η))
      (by nlinarith),
    (tendsto_order.mp hwin_lim).1 (c * criticalUpperRoot c * (1 - η)) h_win_thr⟩⟩⟩⟩)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hlog1, hvn, hrow_hi, hwin_lo⟩ := hN n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ) := by positivity
  have h_hi : (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
      (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ)) ≤ 1 + η := by
    calc (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
          (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ))
        ≤ ((n : ℝ) * ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure (m n) n) /
            (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right
            (integral_maxAssignment_le_mul_integral_prefixSup (m n) (by omega)) hden_pos.le
      _ = ((∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ)) /
            (c * criticalUpperRoot c) := by
          field_simp [hc.ne', hH₀.ne', hnr_pos.ne', hlog_pos.ne']
      _ ≤ (c * criticalUpperRoot c * (1 + η)) / (c * criticalUpperRoot c) :=
          div_le_div_of_nonneg_right hrow_hi.le hcH_pos.le
      _ = 1 + η := by field_simp [hc.ne', hH₀.ne']
  have h_lo : 1 - 2 * η ≤ (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
      (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ)) := by
    have hgreed := mul_integral_prefixSup_le_integral_maxAssignment (m n) hvn.1 hvn.2
    have hcnt_ge : (1 - η) * (n : ℝ) ≤ ((n - v₀ n + 1 : ℕ) : ℝ) := by
      have hsub : ((n - v₀ n + 1 : ℕ) : ℝ) = (n : ℝ) - (v₀ n : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hvn.2]; push_cast; ring
      have hfl : (v₀ n : ℝ) ≤ η * (n : ℝ) := Nat.floor_le (by positivity)
      rw [hsub]; linarith
    have hsup_ge : c * criticalUpperRoot c * (1 - η) * Real.log (n : ℝ) ≤
        ∫ X, (prefixSup n (v₀ n) X : ℝ) ∂multinomialMatrixMeasure (m n) n :=
      (le_div_iff₀ hlog_pos).mp hwin_lo.le
    calc 1 - 2 * η ≤ (1 - η) * (1 - η) := by nlinarith [sq_nonneg η]
      _ = ((1 - η) * (n : ℝ) * (c * criticalUpperRoot c * (1 - η) * Real.log (n : ℝ))) /
            (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ)) := by
          field_simp [hc.ne', hH₀.ne', hnr_pos.ne', hlog_pos.ne']
      _ ≤ (((n - v₀ n + 1 : ℕ) : ℝ) *
            ∫ X, (prefixSup n (v₀ n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) /
            (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hcnt_ge hsup_ge (by positivity) (by positivity)) hden_pos.le
      _ ≤ (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
            (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hgreed hden_pos.le
  rw [Real.dist_eq, abs_lt]; have hη_le : η ≤ ε / 4 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2 (, minimum)**: under `m_n p_n / log n → c` with `1 < c`,
`E[min_σ ∑_i X_{i, σ(i)}] / (c * \widetilde{H}_*(c) * n * log n) → 1`. -/
theorem tendsto_integral_minAssignment_div_critical {m : ℕ → ℕ} {c : ℝ} (hc : 1 < c)
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, minAssignment X ∂multinomialMatrixMeasure (m n) n) /
        (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
  have hc0 : 0 < c := zero_lt_one.trans hc; have hH₀ := criticalLowerRoot_mem_Ioo hc
  have hcH_pos : 0 < c * criticalLowerRoot c := mul_pos hc0 hH₀.1
  rw [Metric.tendsto_atTop]; intro ε hε
  have h4pos : 0 < 4 * (1 + criticalLowerRoot c) := by linarith [hH₀.1]
  let η : ℝ := min (1 / 2) ((ε * criticalLowerRoot c) / (4 * (1 + criticalLowerRoot c)))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (mul_pos hε hH₀.1) h4pos)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let v₀ : ℕ → ℕ := fun n ↦ ⌊η * (n : ℝ)⌋₊; have hv₀_bounds := eventually_floor_mul_bounds hη0 hη1
  have hrow_lim := tendsto_integral_prefixInf_div_log_critical hc hmp
  have hwin_lim := tendsto_integral_prefixInf_div_log_critical_window hc hmp hv₀_bounds
    (tendsto_log_floor_mul_div_log hη0)
  have h_row_thr : c * criticalLowerRoot c * (1 - η) < c * criticalLowerRoot c := by
    simpa using mul_lt_mul_of_pos_left (by linarith : 1 - η < 1) hcH_pos
  have h_win_thr : c * criticalLowerRoot c < c * criticalLowerRoot c * (1 + η) := by
    simpa using mul_lt_mul_of_pos_left (by linarith : 1 < 1 + η) hcH_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_and.mpr ⟨eventually_ge_atTop 2,
    eventually_and.mpr ⟨tendsto_log_natCast_atTop.eventually_ge_atTop 1,
    eventually_and.mpr ⟨tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / η),
    eventually_and.mpr ⟨hv₀_bounds,
    eventually_and.mpr ⟨(tendsto_order.mp hmp).2 (2 * c) (by linarith),
    eventually_and.mpr ⟨(tendsto_order.mp hrow_lim).1 (c * criticalLowerRoot c * (1 - η)) h_row_thr,
    (tendsto_order.mp hwin_lim).2 (c * criticalLowerRoot c * (1 + η)) h_win_thr⟩⟩⟩⟩⟩⟩)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hlog1, hn_eta, hvn, hmp_hi, hrow_lo, hwin_hi⟩ := hN n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ) := by positivity
  have h_lo : 1 - η ≤ (∫ X, minAssignment X ∂multinomialMatrixMeasure (m n) n) /
      (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) := by
    calc 1 - η = (c * criticalLowerRoot c * (1 - η)) / (c * criticalLowerRoot c) := by
          field_simp [hc0.ne', hH₀.1.ne']
      _ ≤ ((∫ X, (prefixInf n n X : ℝ) ∂multinomialMatrixMeasure (m n) n) / Real.log (n : ℝ)) /
            (c * criticalLowerRoot c) := div_le_div_of_nonneg_right hrow_lo.le hcH_pos.le
      _ = ((n : ℝ) * ∫ X, (prefixInf n n X : ℝ) ∂multinomialMatrixMeasure (m n) n) /
            (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) := by
          field_simp [hc0.ne', hH₀.1.ne', hnr_pos.ne', hlog_pos.ne']
      _ ≤ (∫ X, minAssignment X ∂multinomialMatrixMeasure (m n) n) /
            (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_integral_prefixInf_le_integral_minAssignment (m n) (by omega)) hden_pos.le
  have h_hi : (∫ X, minAssignment X ∂multinomialMatrixMeasure (m n) n) /
      (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) ≤ 1 + ε / 2 := by
    have hgreed := integral_minAssignment_le_add_mul_integral_prefixInf (m n) hvn.1 hvn.2
    have hv_sub : ((v₀ n - 1 : ℕ) : ℝ) ≤ η * (n : ℝ) :=
      (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (Nat.floor_le (by positivity))
    have hcnt_le : ((n - v₀ n + 1 : ℕ) : ℝ) ≤ (1 - η) * (n : ℝ) + 2 := by
      have hsub : ((n - v₀ n + 1 : ℕ) : ℝ) = (n : ℝ) - (v₀ n : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hvn.2]; push_cast; ring
      have hlt := Nat.sub_one_lt_floor (η * (n : ℝ)); rw [hsub]; linarith
    have hmp_le : (m n : ℝ) / (n : ℝ) ^ 2 ≤ 2 * c * Real.log (n : ℝ) := by
      have h1 := (div_le_iff₀ hlog_pos).mp hmp_hi.le
      rwa [coe_matrixCellProb_of_one_le (by omega), ← div_eq_mul_inv] at h1
    have hinf_le : ∫ X, (prefixInf n (v₀ n) X : ℝ) ∂multinomialMatrixMeasure (m n) n ≤
        c * criticalLowerRoot c * (1 + η) * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hwin_hi.le
    have hinf_nn : 0 ≤ ∫ X, (prefixInf n (v₀ n) X : ℝ) ∂multinomialMatrixMeasure (m n) n :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hterm1 : (((v₀ n - 1 : ℕ) : ℝ) * ((m n : ℝ) / (n : ℝ) ^ 2)) /
        (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) ≤
        (2 * η) / criticalLowerRoot c := by
      calc (((v₀ n - 1 : ℕ) : ℝ) * ((m n : ℝ) / (n : ℝ) ^ 2)) /
            (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ))
          ≤ ((η * (n : ℝ)) * (2 * c * Real.log (n : ℝ))) /
              (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hv_sub hmp_le (by positivity) (by positivity)) hden_pos.le
        _ = (2 * η) / criticalLowerRoot c := by
            field_simp [hc0.ne', hH₀.1.ne', hnr_pos.ne', hlog_pos.ne']
    have hterm2 : (((n - v₀ n + 1 : ℕ) : ℝ) *
        ∫ X, (prefixInf n (v₀ n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) /
        (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) ≤ 1 + η := by
      have h2n : 2 / (n : ℝ) ≤ η := (div_le_iff₀ hnr_pos).mpr
        (by have := (div_le_iff₀ hη0).mp hn_eta; linarith)
      calc (((n - v₀ n + 1 : ℕ) : ℝ) *
            ∫ X, (prefixInf n (v₀ n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) /
            (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ))
          ≤ (((1 - η) * (n : ℝ) + 2) *
              (c * criticalLowerRoot c * (1 + η) * Real.log (n : ℝ))) /
              (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hcnt_le hinf_le hinf_nn (by nlinarith [hη1])) hden_pos.le
        _ = ((1 - η) + 2 / (n : ℝ)) * (1 + η) := by
            field_simp [hc0.ne', hH₀.1.ne', hnr_pos.ne', hlog_pos.ne']
        _ ≤ 1 * (1 + η) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = 1 + η := one_mul _
    have hη_bound : (2 * η) / criticalLowerRoot c + η ≤ ε / 2 := by
      have h1 : (2 * η) / criticalLowerRoot c + η =
          η * (2 + criticalLowerRoot c) / criticalLowerRoot c := by field_simp [hH₀.1.ne']
      rw [h1, div_le_iff₀ hH₀.1]
      calc η * (2 + criticalLowerRoot c)
          ≤ ((ε * criticalLowerRoot c) / (4 * (1 + criticalLowerRoot c))) *
              (2 + criticalLowerRoot c) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith [hH₀.1])
        _ ≤ (ε * criticalLowerRoot c) / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ h4pos zero_lt_two]
            nlinarith [hH₀.1, hH₀.2, hε, mul_nonneg hε.le hH₀.1.le]
        _ = (ε / 2) * criticalLowerRoot c := by field_simp
    calc (∫ X, minAssignment X ∂multinomialMatrixMeasure (m n) n) /
          (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ))
        ≤ (((v₀ n - 1 : ℕ) : ℝ) * ((m n : ℝ) / (n : ℝ) ^ 2) +
            ((n - v₀ n + 1 : ℕ) : ℝ) *
              ∫ X, (prefixInf n (v₀ n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) /
            (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hgreed hden_pos.le
      _ ≤ (2 * η) / criticalLowerRoot c + (1 + η) := by
          rw [add_div]; exact add_le_add hterm1 hterm2
      _ ≤ 1 + ε / 2 := by linarith
  rw [Real.dist_eq, abs_lt]
  have hη_le' : η ≤ ε / 2 := (min_le_right _ _).trans (by
    rw [div_le_div_iff₀ h4pos zero_lt_two]; nlinarith [hH₀.1, hH₀.2, hε, mul_nonneg hε.le hH₀.1.le])
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2 (, maximum)** for general random matrices `X n`
satisfying `HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_critical
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, maxAssignment (X n ω) ∂(P n)) /
        (c * criticalUpperRoot c * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) :=
  (_root_.Papers.arxiv_2209_05028.tendsto_integral_maxAssignment_div_critical hc hmp).congr
    fun n ↦ by rw [(hX n).integral_eq maxAssignment]

/-- **Theorem 2 (, minimum)** for general random matrices `X n`
satisfying `HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_integral_minAssignment_div_critical
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ} {c : ℝ} (hc : 1 < c)
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, minAssignment (X n ω) ∂(P n)) /
        (c * criticalLowerRoot c * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) :=
  (_root_.Papers.arxiv_2209_05028.tendsto_integral_minAssignment_div_critical hc hmp).congr
    fun n ↦ by rw [(hX n).integral_eq minAssignment]

/-- Concrete non-vacuity witness for Theorem 2: taking $c = 2 > 1$ and
$m_n = \lfloor 2 n^2 \log n \rfloor$ satisfies $m_n p_n / \log n \to 2$ and yields both critical
assignment limits. -/
theorem witness_critical :
    (1 : ℝ) < 2 ∧
      Tendsto (fun n : ℕ ↦
        (⌊2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊ : ℝ) *
          (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, maxAssignment X ∂multinomialMatrixMeasure
          ⌊2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊ n) /
          (2 * criticalUpperRoot 2 * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, minAssignment X ∂multinomialMatrixMeasure
          ⌊2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊ n) /
          (2 * criticalLowerRoot 2 * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
  have hc : (1 : ℝ) < 2 := by norm_num
  have hlog_top := tendsto_log_natCast_atTop
  have hmp : Tendsto (fun n : ℕ ↦
      (⌊2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊ : ℝ) *
        (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 2) := by
    have h_lo : Tendsto (fun n : ℕ ↦ 2 - 1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) atTop (𝓝 2) := by
      have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop := by
        simpa [sq] using tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hsq.atTop_mul_atTop₀ hlog_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds ?_ ?_
    · filter_upwards [hlog_top.eventually_ge_atTop 1,
        eventually_witness_floor_sandwich 2 1 zero_lt_two] with n hlog1 hs
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hlo := hs.1; rw [pow_one, mul_div_cancel_right₀ _ hlog_pos.ne'] at hlo; exact hlo
    · filter_upwards [hlog_top.eventually_ge_atTop 1,
        eventually_witness_floor_sandwich 2 1 zero_lt_two] with n hlog1 hs
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hhi := hs.2; rw [pow_one, mul_div_cancel_right₀ _ hlog_pos.ne'] at hhi; exact hhi
  exact ⟨hc, hmp, tendsto_integral_maxAssignment_div_critical (by linarith) hmp,
    tendsto_integral_minAssignment_div_critical hc hmp⟩

end CriticalRegime

end Papers.arxiv_2209_05028

end

end

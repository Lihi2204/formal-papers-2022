module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineMultiplier
public import Papers.arxiv_2205_01055.Defs
public import TauCeti.Analysis.PDE.Wave.DAlembert

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Sets.Opens
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Raw $W^{1,\infty}(\mathbb{R})$ Tent Counterexample to Strong Time-Continuity

Demonstrates that for raw $W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ tent initial
data `fTent x = max 0 (1 - |x|)` (`tentW1Infty : TauCeti.W1p volume ⊤ ⊤`) and zero initial
velocity, any mild Duhamel evolution curve `U : ℝ → TauCeti.W1p volume ⊤ ⊤` fails strong
$W^{1,\infty}(\mathbb{R})$ continuity at $t = 0$ (`not_continuousWithinAt_w1p_tent_data`),
contrasting with the $BUC^1 \times BUC$ strong continuity proved in `WaveCauchy`
(`main.tex`, Appendix B lines 743–747). Also provides an explicit
$\alpha = 0$ d'Alembert non-vacuity witness `tentFreeWave` satisfying `tentFreeWave 0 = tentW1Infty`
and `¬ ContinuousWithinAt tentFreeWave (Ici 0) 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace intervalIntegral
open scoped Topology

/-! ### Raw $W^{1,\infty}(\mathbb{R})$ Tent Data and Discontinuity at $t = 0$ -/

section TentCounterexample

/-- Tent initial displacement $f(x) = \max(0, 1 - |x|) \in W^{1,\infty}(\mathbb{R})$. -/
def fTent (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- Definitional formula for `fTent`. -/
theorem fTent_def (x : ℝ) : fTent x = max 0 (1 - |x|) := by rfl

/-- Weak derivative of `fTent`: $+1$ on $(-1, 0)$, $-1$ on $(0, 1)$, and $0$ elsewhere. -/
def fTentDeriv (x : ℝ) : ℝ :=
  if -1 < x ∧ x < 0 then 1 else if 0 < x ∧ x < 1 then -1 else 0

/-- Definitional formula for `fTentDeriv`. -/
theorem fTentDeriv_def (x : ℝ) :
    fTentDeriv x = if -1 < x ∧ x < 0 then 1 else if 0 < x ∧ x < 1 then -1 else 0 := by rfl

/-- Continuity of `fTent`. -/
theorem continuous_fTent : Continuous fTent :=
  continuous_const.max (continuous_const.sub continuous_abs)

/-- Pointwise bound `|fTent x| ≤ 1`. -/
theorem abs_fTent_le (x : ℝ) : |fTent x| ≤ 1 := by
  dsimp [fTent]; rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by linarith [abs_nonneg x])

/-- Pointwise bound `|fTentDeriv x| ≤ 1`. -/
theorem abs_fTentDeriv_le (x : ℝ) : |fTentDeriv x| ≤ 1 := by
  dsimp [fTentDeriv]; split_ifs <;> norm_num

/-- Borel measurability of `fTentDeriv`. -/
theorem measurable_fTentDeriv : Measurable fTentDeriv :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id |>.inter
    (measurableSet_lt measurable_id measurable_const)) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id |>.inter
      (measurableSet_lt measurable_id measurable_const)) measurable_const measurable_const)

private lemma intervalIntegrable_fTentDeriv (a b : ℝ) :
    IntervalIntegrable fTentDeriv volume a b := by
  rw [intervalIntegrable_iff]
  have hm : MemLp fTentDeriv ⊤ (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact memLp_top_of_bound measurable_fTentDeriv.aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using abs_fTentDeriv_le y)
  exact hm.integrableOn_of_subset le_top (subset_univ _) (by simp [Real.volume_uIoc])

private lemma fTent_piece {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ y ∈ Ioo a b, HasDerivAt fTent (fTentDeriv y) y) :
    fTent b - fTent a = ∫ y in a..b, fTentDeriv y :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab continuous_fTent.continuousOn hd
    (intervalIntegrable_fTentDeriv a b)).symm

private lemma fTent_sub_zero (x : ℝ) : fTent x - fTent 0 = ∫ y in (0 : ℝ)..x, fTentDeriv y := by
  have h01 : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → a ≤ b → fTent b - fTent a = ∫ y in a..b, fTentDeriv y :=
    fun ha hb hab ↦ fTent_piece hab fun y hy ↦ by
      have heq : fTent =ᶠ[𝓝 y] fun z ↦ 1 - z := by
        filter_upwards [Ioo_mem_nhds (ha.trans_lt hy.1) (hy.2.trans_le hb)] with z hz
        dsimp [fTent]; rw [abs_of_pos hz.1, max_eq_right (by linarith [hz.2])]
      have hdy : fTentDeriv y = -1 := by
        dsimp [fTentDeriv]; split_ifs with h1 h2
        · linarith [ha.trans_lt hy.1, h1.2]
        · rfl
        · exact absurd ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩ h2
      rw [hdy]; exact ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y) |>.congr_deriv
        (by ring)).congr_of_eventuallyEq heq
  have hm10 : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 0 → a ≤ b →
      fTent b - fTent a = ∫ y in a..b, fTentDeriv y :=
    fun ha hb hab ↦ fTent_piece hab fun y hy ↦ by
      have heq : fTent =ᶠ[𝓝 y] fun z ↦ 1 + z := by
        filter_upwards [Ioo_mem_nhds (ha.trans_lt hy.1) (hy.2.trans_le hb)] with z hz
        dsimp [fTent]; rw [abs_of_neg hz.2, max_eq_right (by linarith [hz.1])]; ring
      have hdy : fTentDeriv y = 1 := by
        dsimp [fTentDeriv]; split_ifs with h1 h2
        · rfl
        · linarith [hy.2.trans_le hb, h2.1]
        · exact absurd ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩ h1
      rw [hdy]; exact ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y) |>.congr_deriv
        (by ring)).congr_of_eventuallyEq heq
  have hint_pos : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → fTent b - fTent a = ∫ y in a..b, fTentDeriv y :=
    fun ha hab ↦ fTent_piece hab fun y hy ↦ by
      have heq : fTent =ᶠ[𝓝 y] 0 := by
        filter_upwards [Ioi_mem_nhds (ha.trans_lt hy.1)] with z (hz : 1 < z)
        dsimp [fTent]; rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
      have hdy : fTentDeriv y = 0 := by
        dsimp [fTentDeriv]; split_ifs with h1 h2
        · linarith [ha.trans_lt hy.1, h1.2]
        · linarith [ha.trans_lt hy.1, h2.2]
        · rfl
      rw [hdy]; exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq heq
  have hint_neg : ∀ {a b : ℝ}, a ≤ b → b ≤ -1 → fTent b - fTent a = ∫ y in a..b, fTentDeriv y :=
    fun hab hb ↦ fTent_piece hab fun y hy ↦ by
      have heq : fTent =ᶠ[𝓝 y] 0 := by
        filter_upwards [Iio_mem_nhds (hy.2.trans_le hb)] with z (hz : z < -1)
        dsimp [fTent]; rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
      have hdy : fTentDeriv y = 0 := by
        dsimp [fTentDeriv]; split_ifs with h1 h2
        · linarith [hy.2.trans_le hb, h1.1]
        · linarith [hy.2.trans_le hb, h2.1]
        · rfl
      rw [hdy]; exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq heq
  rcases le_total 0 x with hx0 | hx0
  · rcases le_total x 1 with hx1 | hx1
    · exact h01 le_rfl hx1 hx0
    · have := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_fTentDeriv 0 1) (intervalIntegrable_fTentDeriv 1 x)
      linarith [h01 le_rfl le_rfl zero_le_one, hint_pos le_rfl hx1]
  · rw [← neg_sub (fTent 0) (fTent x), intervalIntegral.integral_symm, neg_inj]
    rcases le_total (-1) x with hxm | hxm
    · exact hm10 hxm le_rfl hx0
    · have := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_fTentDeriv x (-1)) (intervalIntegrable_fTentDeriv (-1) 0)
      linarith [hint_neg hxm le_rfl, hm10 le_rfl le_rfl (by norm_num : (-1 : ℝ) ≤ 0)]

/-- Fundamental theorem of calculus for `fTent` and `fTentDeriv`. -/
theorem fTent_ftc : ∀ a b : ℝ, a ≤ b → fTent b - fTent a = ∫ y in a..b, fTentDeriv y :=
  fun a b _ ↦ by
    linarith [fTent_sub_zero a, fTent_sub_zero b, intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_fTentDeriv 0 b) (intervalIntegrable_fTentDeriv 0 a)]

/-- Tent function `fTent` lifted to `TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤`. -/
def tentW1Infty : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤ :=
  TauCeti.W1p.ofRealLineW1Infty continuous_fTent ⟨1, abs_fTent_le⟩ ⟨1, abs_fTentDeriv_le⟩
    measurable_fTentDeriv.aestronglyMeasurable fTent_ftc

/-- Definitional formula for `tentW1Infty`. -/
theorem tentW1Infty_def :
    tentW1Infty = TauCeti.W1p.ofRealLineW1Infty continuous_fTent ⟨1, abs_fTent_le⟩
      ⟨1, abs_fTentDeriv_le⟩ measurable_fTentDeriv.aestronglyMeasurable fTent_ftc := by rfl

/-- Almost-everywhere value of `tentW1Infty`. -/
theorem tentW1Infty_value_ae : (W1p.value tentW1Infty : ℝ → ℝ) =ᵐ[volume] fTent :=
  TauCeti.W1p.value_ofRealLineW1Infty_ae continuous_fTent ⟨1, abs_fTent_le⟩ ⟨1, abs_fTentDeriv_le⟩
    measurable_fTentDeriv.aestronglyMeasurable fTent_ftc

/-- Almost-everywhere gradient of `tentW1Infty`. -/
theorem tentW1Infty_gradient_ae : (W1p.gradient tentW1Infty : ℝ → ℝ) =ᵐ[volume] fTentDeriv :=
  TauCeti.W1p.gradient_ofRealLineW1Infty_ae continuous_fTent ⟨1, abs_fTent_le⟩
    ⟨1, abs_fTentDeriv_le⟩ measurable_fTentDeriv.aestronglyMeasurable fTent_ftc

/-- Failure of strong $W^{1,\infty}(\mathbb{R})$ time-continuity at $t = 0$ for any mild
evolution curve starting from raw $W^{1,\infty} \times L^\infty$ tent data `(fTent, 0)`. -/
theorem not_continuousWithinAt_w1p_tent_data {α t₀ R : ℝ} (ht₀ : 0 < t₀)
    {v : ℝ → ℝ → ℝ}
    (hv_meas : ∀ s ∈ Ico 0 t₀, AEStronglyMeasurable (v s) volume)
    (hv_int : ∀ x : ℝ, ∀ t ∈ Ico 0 t₀,
      IntervalIntegrable (fun s ↦ ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2) volume 0 t)
    (hv_bd : ∀ s ∈ Ico 0 t₀, ∀ y : ℝ, |v s y| ≤ R)
    (U : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤)
    (hU : ∀ t ∈ Ico 0 t₀, (W1p.value (U t) : ℝ → ℝ) =ᵐ[volume] fun x ↦
      dAlembert fTent 0 t x +
        (α / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2) :
    ¬ ContinuousWithinAt U (Ici 0) 0 := by
  intro hcont
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
  set t : ℝ := min (t₀ / 2) (min (1 / 4) (min (δ / 2) (1 / (4 * (|α| * R ^ 2 + 1)))))
  have ht_pos : 0 < t :=
    lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have ht_lt_t₀ : t < t₀ := (min_le_left _ _).trans_lt (by linarith)
  have ht_Ico : t ∈ Ico 0 t₀ := ⟨ht_pos.le, ht_lt_t₀⟩
  have ht_small : t ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
  have hUt_dist : dist (U t) (U 0) < 1 / 2 := hball ht_pos.le ht_dist
  set a : ℝ := t / 4; set b : ℝ := 3 * t / 4
  have hab : a < b := by dsimp [a, b]; linarith
  let D : ℝ → ℝ := fun x ↦ (α / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2
  have hD_lip : ∀ x₁ x₂ : ℝ, |D x₂ - D x₁| ≤ |α| * R ^ 2 * t * |x₂ - x₁| := by
    let F : ℝ → ℝ → ℝ := fun s y ↦ (v s y) ^ 2
    have hF_int : ∀ s ∈ Icc 0 t, ∀ u₁ u₂ : ℝ, IntervalIntegrable (F s) volume u₁ u₂ :=
      fun s hs u₁ u₂ ↦ by
        have hs₀ : s ∈ Ico 0 t₀ := ⟨hs.1, hs.2.trans_lt ht_lt_t₀⟩
        have hm : MemLp (F s) ⊤ (volume.restrict univ) := by
          rw [Measure.restrict_univ]
          exact memLp_top_of_bound ((hv_meas s hs₀).pow 2) (R ^ 2)
            (Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd s hs₀ y) 2)
        rw [intervalIntegrable_iff]
        exact hm.integrableOn_of_subset le_top (subset_univ _) (by simp [Real.volume_uIoc])
    have hle : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → |D x₂ - D x₁| ≤ |α| * R ^ 2 * t * (x₂ - x₁) := by
      intro x₁ x₂ hx₁₂
      have hI_in : ∀ s ∈ Icc 0 t,
          |(∫ y in (x₂ - t + s)..(x₂ + t - s), F s y) -
            ∫ y in (x₁ - t + s)..(x₁ + t - s), F s y| ≤ 2 * R ^ 2 * (x₂ - x₁) := fun s hs ↦ by
        have hs₀ : s ∈ Ico 0 t₀ := ⟨hs.1, hs.2.trans_lt ht_lt_t₀⟩
        have h1 : (∫ y in (x₂ - t + s)..(x₂ + t - s), F s y) -
            ∫ y in (x₁ - t + s)..(x₁ + t - s), F s y =
            (∫ y in (x₁ + t - s)..(x₂ + t - s), F s y) -
              ∫ y in (x₁ - t + s)..(x₂ - t + s), F s y := by
          have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hF_int s hs (x₁ - t + s) (x₂ - t + s))
            (hF_int s hs (x₂ - t + s) (x₂ + t - s))
          have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hF_int s hs (x₁ - t + s) (x₁ + t - s))
            (hF_int s hs (x₁ + t - s) (x₂ + t - s))
          linarith
        rw [h1, ← Real.norm_eq_abs]
        have hn : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ → ‖∫ y in u₁..u₂, F s y‖ ≤ R ^ 2 * (u₂ - u₁) :=
          fun u₁ u₂ hu ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun y _ ↦ by
            rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd s hs₀ y) 2).trans_eq
            (by rw [abs_of_nonneg (sub_nonneg.2 hu), mul_comm])
        exact (norm_sub_le _ _).trans (by
          linarith [hn (x₁ + t - s) (x₂ + t - s) (by linarith),
            hn (x₁ - t + s) (x₂ - t + s) (by linarith)])
      dsimp [D]; rw [← mul_sub, abs_mul,
        ← intervalIntegral.integral_sub (hv_int x₂ t ht_Ico) (hv_int x₁ t ht_Ico)]
      have houter : |∫ s in (0 : ℝ)..t, ((∫ y in (x₂ - t + s)..(x₂ + t - s), F s y) -
          ∫ y in (x₁ - t + s)..(x₁ + t - s), F s y)| ≤ 2 * R ^ 2 * (x₂ - x₁) * t := by
        rw [← Real.norm_eq_abs]
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := 2 * R ^ 2 * (x₂ - x₁)) fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact hI_in s (uIcc_of_le ht_pos.le ▸ uIoc_subset_uIcc hs)
        simpa [abs_of_pos ht_pos] using hni
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc (|α| / 2) * |∫ s in (0 : ℝ)..t, _| ≤ (|α| / 2) * (2 * R ^ 2 * (x₂ - x₁) * t) := by
            gcongr
        _ = |α| * R ^ 2 * t * (x₂ - x₁) := by ring
    intro x₁ x₂
    rcases le_total x₁ x₂ with hx | hx
    · simpa [abs_of_nonneg (sub_nonneg.2 hx)] using hle x₁ x₂ hx
    · rw [abs_sub_comm (D x₂), abs_sub_comm x₂ x₁, abs_of_nonneg (sub_nonneg.2 hx)]
      exact hle x₂ x₁ hx
  have hD_lip_ab : |D b - D a| ≤ |α| * R ^ 2 * t * (b - a) := by
    simpa [abs_of_pos (sub_pos.2 hab)] using hD_lip a b
  have hD_cont : Continuous D := by
    have hlip : LipschitzWith (Real.toNNReal (|α| * R ^ 2 * t)) D :=
      LipschitzWith.of_dist_le_mul fun x₂ x₁ ↦ by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        exact hD_lip x₁ x₂
    exact hlip.continuous
  have hUt_val : ∀ x ∈ Ioo 0 t, dAlembert fTent 0 t x = 1 - t := fun x hx ↦ by
    rw [dAlembert_def]; simp only [Pi.zero_apply, intervalIntegral.integral_zero, smul_eq_mul,
      mul_zero, add_zero]
    dsimp [fTent]
    rw [abs_of_pos (by linarith [hx.1]), abs_of_neg (by linarith [hx.2]),
      max_eq_right (by linarith [hx.2, ht_small]), max_eq_right (by linarith [hx.1, ht_small])]
    ring
  have hfT_ab : fTent b - fTent a = -(b - a) := by
    dsimp [fTent]
    rw [abs_of_pos (by dsimp [b]; linarith), abs_of_pos (by dsimp [a]; linarith),
      max_eq_right (by dsimp [b]; linarith), max_eq_right (by dsimp [a]; linarith)]; ring
  have hwd := ((TauCeti.W1p.hasWeakFDerivOn (U t - U 0)).hasWeakLineDerivOn 1).mono
    (le_top : ⟨Ioo a b, isOpen_Ioo⟩ ≤ ⊤)
  have hint_grad : IntegrableOn (fun x ↦ innerSL ℝ (W1p.gradient (U t -
      U 0) x) (1 : ℝ)) (Ioo a b) := by
    have hmem : IntegrableOn (W1p.gradient (U t - U 0)) (Ioo a b) := by
      have hm := Lp.memLp (W1p.gradient (U t - U 0))
      have hm' : MemLp (W1p.gradient (U t - U 0)) ⊤ (volume.restrict (univ : Set ℝ)) := by
        simpa [Opens.coe_top] using hm
      exact hm'.integrableOn_of_subset le_top (subset_univ _) (by simp [Real.volume_Ioo])
    exact ((innerSL ℝ (1 : ℝ)).integrable_comp hmem).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm])
  have hsub_ae : (W1p.value (U t - U 0) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (1 - t + D x) - fTent x := by
    have h1 : (W1p.value (U t - U 0) : ℝ → ℝ) =ᵐ[volume]
        (W1p.value (U t) : ℝ → ℝ) - (W1p.value (U 0) : ℝ → ℝ) := by
      simpa [Opens.coe_top, Measure.restrict_univ] using W1p.value_sub_ae (U t) (U 0)
    have h2 := hU t ht_Ico
    have h3 : (W1p.value (U 0) : ℝ → ℝ) =ᵐ[volume] fTent := by
      filter_upwards [hU 0 ⟨le_rfl, ht₀⟩] with x hx
      rw [dAlembert_def] at hx
      simp only [Pi.zero_apply, add_zero, sub_zero, intervalIntegral.integral_same, smul_eq_mul,
        mul_zero] at hx
      linarith
    filter_upwards [ae_mono (Measure.restrict_le_self) (h1.trans (h2.sub h3)),
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, Pi.sub_apply, hUt_val x ⟨(by dsimp [a] at hmem; linarith [hmem.1]),
      (by dsimp [b] at hmem; linarith [hmem.2])⟩]
  have hftc := hwd.integral_eq_sub hint_grad
    ((continuous_const.add hD_cont).sub continuous_fTent).continuousOn hsub_ae
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  have h_lhs : 1 - |α| * R ^ 2 * t ≤ ‖W1p.gradient (U t - U 0)‖ := by
    have heq : ∫ r in a..b, innerSL ℝ (W1p.gradient (U t - U 0) r) (1 : ℝ) =
        (D b - D a) + (b - a) := by
      dsimp only [Pi.add_apply, Pi.sub_apply] at hftc
      rw [hftc]; linarith [hfT_ab]
    have hbd_int : |∫ r in a..b, innerSL ℝ (W1p.gradient (U t - U 0) r) (1 : ℝ)| ≤
        ‖W1p.gradient (U t - U 0)‖ * (b - a) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_).trans_eq
        (by rw [abs_of_pos (sub_pos.2 hab), mul_comm])
      have hbd_ae : ∀ᵐ x, |W1p.gradient (U t - U 0) x| ≤ ‖W1p.gradient (U t - U 0)‖ := by
        simpa [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs] using
          Lp.ae_norm_le_norm_top (W1p.gradient (U t - U 0))
      filter_upwards [hbd_ae] with x hx _
      rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
      exact hx
    have hlow : (1 - |α| * R ^ 2 * t) * (b - a) ≤ (D b - D a) + (b - a) := by
      have := neg_le_of_abs_le hD_lip_ab
      linarith
    have hba_pos : 0 < b - a := sub_pos.2 hab
    nlinarith [le_abs_self ((D b - D a) + (b - a)), heq ▸ hbd_int]
  have h_norm : ‖W1p.gradient (U t - U 0)‖ ≤ dist (U t) (U 0) :=
    (TauCeti.W1p.norm_gradient_le (U t - U 0)).trans_eq (dist_eq_norm _ _).symm
  have h_t_small2 : |α| * R ^ 2 * t ≤ 1 / 4 := by
    have ht4 : t ≤ 1 / (4 * (|α| * R ^ 2 + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have : |α| * R ^ 2 * t ≤ (|α| * R ^ 2 + 1) * t := by nlinarith [ht_pos]
    have : (|α| * R ^ 2 + 1) * (1 / (4 * (|α| * R ^ 2 + 1))) = 1 / 4 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ |α| * R ^ 2 + 1)]
  linarith

private lemma continuous_dAlembert_fTent (t : ℝ) : Continuous (dAlembert fTent 0 t) := by
  have heq : dAlembert fTent 0 t = fun x ↦ (2 : ℝ)⁻¹ • (fTent (x + t) + fTent (x - t)) :=
    funext fun x ↦ dAlembert_zero_right fTent t x
  rw [heq]
  exact ((continuous_fTent.comp (continuous_id.add continuous_const)).add
    (continuous_fTent.comp (continuous_id.sub continuous_const))).const_smul (2 : ℝ)⁻¹

private lemma abs_dAlembert_fTent_le (t x : ℝ) : |dAlembert fTent 0 t x| ≤ 1 := by
  rw [dAlembert_zero_right, smul_eq_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
  linarith [abs_add_le (fTent (x + t)) (fTent (x - t)), abs_fTent_le (x + t), abs_fTent_le (x - t)]

private lemma abs_tentFreeVel_le (s y : ℝ) :
    |(1 / 2 : ℝ) * (fTentDeriv (y + s) + fTentDeriv (y - s))| ≤ 1 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_add_le (fTentDeriv (y + s)) (fTentDeriv (y - s)),
    abs_fTentDeriv_le (y + s), abs_fTentDeriv_le (y - s)]

private lemma measurable_tentFreeVel :
    Measurable (uncurry fun s y : ℝ ↦ (1 / 2 : ℝ) * (fTentDeriv (y + s) + fTentDeriv (y - s))) :=
  measurable_const.mul ((measurable_fTentDeriv.comp (measurable_snd.add measurable_fst)).add
    (measurable_fTentDeriv.comp (measurable_snd.sub measurable_fst)))

private lemma intervalIntegrable_tent_shift {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : ∀ y, |g y| ≤ C) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  have hm : MemLp g ⊤ (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact memLp_top_of_bound hg C
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC y)
  exact hm.integrableOn_of_subset le_top (subset_univ _) (by simp [Real.volume_uIoc])

private lemma tentFreeWave_ftc (t a b : ℝ) (hab : a ≤ b) :
    dAlembert fTent 0 t b - dAlembert fTent 0 t a =
      ∫ y in a..b, (1 / 2 : ℝ) * (fTentDeriv (y + t) + fTentDeriv (y - t)) := by
  rw [dAlembert_zero_right, dAlembert_zero_right, smul_eq_mul, smul_eq_mul]
  have hadd : fTent (b + t) - fTent (a + t) = ∫ y in a..b, fTentDeriv (y + t) := by
    rw [fTent_ftc (a + t) (b + t) (by linarith), ← intervalIntegral.integral_comp_add_right]
  have hsub : fTent (b - t) - fTent (a - t) = ∫ y in a..b, fTentDeriv (y - t) := by
    rw [fTent_ftc (a - t) (b - t) (by linarith), ← intervalIntegral.integral_comp_sub_right]
  have hi1 : IntervalIntegrable (fun y ↦ fTentDeriv (y + t)) volume a b :=
    intervalIntegrable_tent_shift
      (measurable_fTentDeriv.comp (measurable_id.add_const t)).aestronglyMeasurable
      1 (fun y ↦ abs_fTentDeriv_le (y + t)) a b
  have hi2 : IntervalIntegrable (fun y ↦ fTentDeriv (y - t)) volume a b :=
    intervalIntegrable_tent_shift
      (measurable_fTentDeriv.comp (measurable_id.sub_const t)).aestronglyMeasurable
      1 (fun y ↦ abs_fTentDeriv_le (y - t)) a b
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2]
  linarith

/-- Explicit $\alpha = 0$ free d'Alembert evolution from `(tentW1Infty, 0)` in
`TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤`, serving as an unconditional non-vacuity witness for
`not_continuousWithinAt_w1p_tent_data`. -/
def tentFreeWave (t : ℝ) : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤ :=
  TauCeti.W1p.ofRealLineW1Infty (continuous_dAlembert_fTent t) ⟨1, abs_dAlembert_fTent_le t⟩
    ⟨1, abs_tentFreeVel_le t⟩
    (measurable_tentFreeVel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (tentFreeWave_ftc t)

/-- Almost-everywhere value of `tentFreeWave t`. -/
theorem tentFreeWave_value_ae (t : ℝ) :
    (W1p.value (tentFreeWave t) : ℝ → ℝ) =ᵐ[volume] dAlembert fTent 0 t := by
  dsimp only [tentFreeWave]
  exact TauCeti.W1p.value_ofRealLineW1Infty_ae (continuous_dAlembert_fTent t)
    ⟨1, abs_dAlembert_fTent_le t⟩ ⟨1, abs_tentFreeVel_le t⟩
    (measurable_tentFreeVel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (tentFreeWave_ftc t)

/-- Almost-everywhere gradient of `tentFreeWave t`. -/
theorem tentFreeWave_gradient_ae (t : ℝ) :
    (W1p.gradient (tentFreeWave t) : ℝ → ℝ) =ᵐ[volume]
      fun y ↦ (1 / 2 : ℝ) * (fTentDeriv (y + t) + fTentDeriv (y - t)) := by
  dsimp only [tentFreeWave]
  exact TauCeti.W1p.gradient_ofRealLineW1Infty_ae (continuous_dAlembert_fTent t)
    ⟨1, abs_dAlembert_fTent_le t⟩ ⟨1, abs_tentFreeVel_le t⟩
    (measurable_tentFreeVel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (tentFreeWave_ftc t)

/-- At `t = 0`, `tentFreeWave 0` coincides with `tentW1Infty`. -/
theorem tentFreeWave_zero : tentFreeWave 0 = tentW1Infty := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have h1 : (W1p.value (tentFreeWave 0) : ℝ → ℝ) =ᵐ[volume] fTent := by
    filter_upwards [tentFreeWave_value_ae 0] with x hx
    simpa [dAlembert_time_zero] using hx
  have h2 := h1.trans tentW1Infty_value_ae.symm
  simpa [Opens.coe_top, Measure.restrict_univ] using h2

private lemma intervalIntegrable_tentFreeWave_sq (x : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ ∫ y in (x - t + s)..(x + t - s),
      ((1 / 2 : ℝ) * (fTentDeriv (y + s) + fTentDeriv (y - s))) ^ 2) volume 0 t := by
  let F : ℝ → ℝ → ℝ := fun s y ↦ ((1 / 2 : ℝ) * (fTentDeriv (y + s) + fTentDeriv (y - s))) ^ 2
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | x - t + p.1 < p.2 ∧ p.2 ≤ x + t - p.1}
  let G : ℝ × ℝ → ℝ := A.indicator (uncurry F)
  have hA : MeasurableSet A :=
    (measurableSet_lt ((measurable_const.sub measurable_const).add measurable_fst)
      measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_const.add measurable_const).sub measurable_fst))
  have hG_meas : StronglyMeasurable G := by
    change StronglyMeasurable (A.indicator (uncurry fun s y : ℝ ↦
      ((1 / 2 : ℝ) * (fTentDeriv (y + s) + fTentDeriv (y - s))) ^ 2))
    exact ((measurable_tentFreeVel.pow_const 2).indicator hA).stronglyMeasurable
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let ν : Measure ℝ := volume.restrict (Icc (x - t) (x + t))
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hG_int : Integrable G (μ.prod ν) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [G, indicator]; split_ifs
    · dsimp [uncurry, F]; rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_tentFreeVel_le p.1 p.2) 2).trans_eq (by norm_num)
    · norm_num
  have hprod := hG_int.integral_prod_left
  have heq : (fun s ↦ ∫ y in (x - t + s)..(x + t - s), F s y) =ᵐ[μ]
      fun s ↦ ∫ y, G (s, y) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hle : x - t + s ≤ x + t - s := by linarith [hs.2]
    have hset : Ioc (x - t + s) (x + t - s) = (Icc (x - t) (x + t)) ∩
        Ioc (x - t + s) (x + t - s) := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      exact ⟨fun h ↦ ⟨⟨by linarith [h.1, hs.1], by linarith [h.2, hs.1]⟩, h⟩, fun h ↦ h.2⟩
    have hind : ∀ y, G (s, y) = (Ioc (x - t + s) (x + t - s)).indicator (F s) y := fun y ↦ by
      simp [G, A, indicator, mem_Ioc]
    calc ∫ y in (x - t + s)..(x + t - s), F s y
        = ∫ y in Ioc (x - t + s) (x + t - s), F s y := intervalIntegral.integral_of_le hle
      _ = ∫ y in (Icc (x - t) (x + t)) ∩ Ioc (x - t + s) (x + t - s), F s y := by rw [← hset]
      _ = ∫ y, (Ioc (x - t + s) (x + t - s)).indicator (F s) y ∂ν := by
          change _ = ∫ y in Icc (x - t) (x + t), (Ioc (x - t + s) (x + t - s)).indicator (F s) y
          rw [setIntegral_indicator measurableSet_Ioc]
      _ = ∫ y, G (s, y) ∂ν := integral_congr_ae (Eventually.of_forall fun y ↦ (hind y).symm)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  change Integrable (fun s ↦ ∫ y in (x - t + s)..(x + t - s), F s y) μ
  exact hprod.congr heq.symm

/-- `tentFreeWave` fails strong $W^{1,\infty}(\mathbb{R})$ continuity from the right at $t = 0$. -/
theorem not_continuousWithinAt_tentFreeWave : ¬ ContinuousWithinAt tentFreeWave (Ici 0) 0 := by
  refine not_continuousWithinAt_w1p_tent_data (α := 0) (t₀ := 1) (R := 1) one_pos
    (v := fun s y ↦ (1 / 2 : ℝ) * (fTentDeriv (y + s) + fTentDeriv (y - s)))
    (fun s _ ↦ (measurable_tentFreeVel.comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable)
    (fun x t ht ↦ intervalIntegrable_tentFreeWave_sq x ht)
    (fun s _ y ↦ abs_tentFreeVel_le s y) tentFreeWave fun t _ ↦ ?_
  filter_upwards [tentFreeWave_value_ae t] with x hx
  simpa using hx

end TentCounterexample

end Papers.arxiv_2205_01055

end

end


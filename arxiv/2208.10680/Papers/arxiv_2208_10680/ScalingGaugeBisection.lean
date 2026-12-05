module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v1,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10680.ResolventDisplacement

/-!
# Degree-(1, 4) Scaling Gauges and Geometric-Mean Bracketing-Bisection

General degree-$(1, 4)$ scalar scaling gauges and Problem B interval/bracketing/bisection theory on
real Hilbert spaces under standard Lean axioms:

1. **General degree-$(1, 4)$ scaling gauges**: `IsScalingGauge`, proving strict monotonicity,
   boundary limits at $0^+$ and $+\infty$, unique inverse thresholds `gaugeRhoLow` and
   `gaugeRhoHigh`, closed-interval characterization of the admissible step-size set, fourth-root
   ratio lower bounds, one-shot bracketing rules, and finite termination of iterated geometric-mean
   bisection (`geomBisecMid`, `geomBisecStep`, `IsScalingGauge.exists_geomBisec_hit`).
2. **Problem B specialization**: `isScalingGauge_probBTestFun` (for $0 \notin T(z)$ and
   $a, b \ge 0$), `isScalingGauge_probBTestFun_of_b_pos` (for $a \ge 0$ and $b > 0$),
   `probBRhoLow`, `probBRhoHigh`, `probB_interval_spec`, `probB_bracket_of_lt`,
   `probB_bracket_of_gt`, and `probB_exists_geomBisec_hit`.

## Main declarations

- Scaling gauge & geometric-mean bisection: `IsScalingGauge`, `isScalingGauge_def`,
  `isScalingGauge_iff`, `IsScalingGauge.strictMonoOn`, `IsScalingGauge.tendsto_nhdsGT_zero`,
  `IsScalingGauge.tendsto_atTop`, `IsScalingGauge.const_mul`, `gaugeRhoLow`, `gaugeRhoHigh`,
  `IsScalingGauge.gaugeRhoLow_pos`, `IsScalingGauge.gaugeRhoHigh_pos`,
  `IsScalingGauge.gaugeRhoLow_lt_gaugeRhoHigh`, `IsScalingGauge.apply_gaugeRhoLow`,
  `IsScalingGauge.apply_gaugeRhoHigh`, `IsScalingGauge.solSet_eq_Icc`,
  `IsScalingGauge.rpow_quarter_div_le_div`, `IsScalingGauge.div_le_div_pow_four`,
  `IsScalingGauge.div_le_div`, `IsScalingGauge.bracket_of_lt`, `IsScalingGauge.bracket_of_gt`,
  `geomBisecMid`, `geomBisecStep`, `IsScalingGauge.exists_geomBisec_hit`,
  `isScalingGauge_quadLinear`.
- Problem B interval & bracketing theorems: `isScalingGauge_probBTestFun`,
  `isScalingGauge_probBTestFun_of_b_pos`, `probBTestFun_pos`, `strictMonoOn_probBTestFun`,
  `continuousOn_probBTestFun`, `tendsto_probBTestFun_nhdsGT_zero`, `tendsto_probBTestFun_atTop`,
  `probBRhoLow`, `probBRhoHigh`, `probB_interval_spec`, `probB_bracket_of_lt`,
  `probB_bracket_of_gt`, `probB_exists_geomBisec_hit`.

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`, Section 5.2):
- , : `IsScalingGauge`, `gaugeRhoLow`, `gaugeRhoHigh`,
  `isScalingGauge_probBTestFun`, `isScalingGauge_probBTestFun_of_b_pos`, `probBTestFun_pos`,
  `strictMonoOn_probBTestFun`, `continuousOn_probBTestFun`, `tendsto_probBTestFun_nhdsGT_zero`,
  `tendsto_probBTestFun_atTop`, `probBRhoLow`, `probBRhoHigh`, `probB_interval_spec`.
- , , : `IsScalingGauge.bracket_of_lt`,
  `IsScalingGauge.bracket_of_gt`, `geomBisecMid`, `geomBisecStep`,
  `IsScalingGauge.exists_geomBisec_hit`, `probB_bracket_of_lt`, `probB_bracket_of_gt`,
  `probB_exists_geomBisec_hit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. General Degree-(1, 4) Scaling Gauges and Geometric-Mean Bisection -/

section ScalingGauge

/-- A positive continuous scalar gauge $f : \mathbb{R} \to \mathbb{R}$ on $(0, \infty)$ satisfying
the degree-$(1, 4)$ multiplicative scaling inequalities
$\frac{\rho}{\mu} f(\mu) \le f(\rho) \le \left(\frac{\rho}{\mu}\right)^4 f(\mu)$ whenever
$0 < \mu < \rho$. -/
def IsScalingGauge (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ioi 0) ∧ (∀ ρ > 0, 0 < f ρ) ∧
    ∀ ⦃μ ρ : ℝ⦄, 0 < μ → μ < ρ → ρ / μ * f μ ≤ f ρ ∧ f ρ ≤ (ρ / μ) ^ 4 * f μ

/-- Definitional unfolding of `IsScalingGauge`. -/
theorem isScalingGauge_def (f : ℝ → ℝ) :
    IsScalingGauge f ↔ ContinuousOn f (Set.Ioi 0) ∧ (∀ ρ > 0, 0 < f ρ) ∧
      ∀ ⦃μ ρ : ℝ⦄, 0 < μ → μ < ρ → ρ / μ * f μ ≤ f ρ ∧ f ρ ≤ (ρ / μ) ^ 4 * f μ := Iff.rfl

@[simp, grind =]
theorem isScalingGauge_iff {f : ℝ → ℝ} :
    IsScalingGauge f ↔ ContinuousOn f (Set.Ioi 0) ∧ (∀ ρ > 0, 0 < f ρ) ∧
      ∀ ⦃μ ρ : ℝ⦄, 0 < μ → μ < ρ → ρ / μ * f μ ≤ f ρ ∧ f ρ ≤ (ρ / μ) ^ 4 * f μ := Iff.rfl

/-- Continuity on $(0, \infty)$ of a degree-$(1, 4)$ scaling gauge. -/
theorem IsScalingGauge.continuousOn {f : ℝ → ℝ} (hf : IsScalingGauge f) :
    ContinuousOn f (Set.Ioi 0) := hf.1

/-- Positivity on $(0, \infty)$ of a degree-$(1, 4)$ scaling gauge. -/
theorem IsScalingGauge.pos {f : ℝ → ℝ} (hf : IsScalingGauge f) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < f ρ := hf.2.1 ρ hρ

/-- Degree-$(1, 4)$ multiplicative bounds of a scaling gauge for $0 < \mu < \rho$. -/
theorem IsScalingGauge.bounds {f : ℝ → ℝ} (hf : IsScalingGauge f) {μ ρ : ℝ}
    (hμ : 0 < μ) (hμρ : μ < ρ) :
    ρ / μ * f μ ≤ f ρ ∧ f ρ ≤ (ρ / μ) ^ 4 * f μ := hf.2.2 hμ hμρ

/-- Positive scalar multiples of a degree-$(1, 4)$ scaling gauge remain degree-$(1, 4)$ scaling
gauges. -/
theorem IsScalingGauge.const_mul {f : ℝ → ℝ} (hf : IsScalingGauge f) {c : ℝ} (hc : 0 < c) :
    IsScalingGauge (fun ρ ↦ c * f ρ) := by
  refine ⟨continuousOn_const.mul hf.continuousOn, fun ρ hρ ↦ mul_pos hc (hf.pos hρ),
    fun μ ρ hμ hμρ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hf.bounds hμ hμρ
  constructor
  · calc ρ / μ * (c * f μ) = c * (ρ / μ * f μ) := by ring
      _ ≤ c * f ρ := mul_le_mul_of_nonneg_left h1 hc.le
  · calc c * f ρ ≤ c * ((ρ / μ) ^ 4 * f μ) := mul_le_mul_of_nonneg_left h2 hc.le
      _ = (ρ / μ) ^ 4 * (c * f μ) := by ring

/-- Every degree-$(1, 4)$ scaling gauge is strictly increasing on $(0, \infty)$. -/
theorem IsScalingGauge.strictMonoOn {f : ℝ → ℝ} (hf : IsScalingGauge f) :
    StrictMonoOn f (Set.Ioi 0) := by
  intro μ hμ ρ _ hμρ
  rw [Set.mem_Ioi] at hμ
  have h1 : 1 < ρ / μ := (one_lt_div hμ).mpr hμρ
  have hfμ : 0 < f μ := hf.pos hμ
  have hlt : f μ < ρ / μ * f μ := lt_mul_of_one_lt_left hfμ h1
  exact hlt.trans_le (hf.bounds hμ hμρ).1

/-- Every degree-$(1, 4)$ scaling gauge converges to $0$ as $\rho \to 0^+$. -/
theorem IsScalingGauge.tendsto_nhdsGT_zero {f : ℝ → ℝ} (hf : IsScalingGauge f) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (g := fun ρ ↦ ρ * f 1) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (hf.pos (Set.mem_Ioi.mp hρ)).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
    have h1 := (hf.bounds hρ.1 hρ.2).1
    have hmul := mul_le_mul_of_nonneg_left h1 hρ.1.le
    rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hρ.1.ne', one_mul] at hmul
  · simpa using (continuous_id.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).mul_const (f 1)

/-- Every degree-$(1, 4)$ scaling gauge diverges to $+\infty$ as $\rho \to +\infty$. -/
theorem IsScalingGauge.tendsto_atTop {f : ℝ → ℝ} (hf : IsScalingGauge f) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const (hf.pos zero_lt_one))
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
  have h1 := (hf.bounds zero_lt_one hρ).1
  rwa [div_one] at h1

private lemma exists_pos_apply_eq_of_isScalingGauge {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ : ℝ} (hθ : 0 < θ) : ∃ ρ : ℝ, 0 < ρ ∧ f ρ = θ := by
  have hf1 : 0 < f 1 := hf.pos zero_lt_one
  let a : ℝ := min (1 / 2) (θ / (2 * f 1))
  let b : ℝ := max 2 (2 * θ / f 1)
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have ha_lt_one : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hb_gt_one : 1 < b := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hab : a ≤ b := (ha_lt_one.trans hb_gt_one).le
  have hfa : f a ≤ θ := by
    have h1 := (hf.bounds ha_pos ha_lt_one).1
    have hle : f a ≤ a * f 1 := by
      have hmul := mul_le_mul_of_nonneg_left h1 ha_pos.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at hmul
    have ha_bound : a * f 1 ≤ θ / 2 := by
      have hmin : a ≤ θ / (2 * f 1) := min_le_right _ _
      calc a * f 1 ≤ θ / (2 * f 1) * f 1 := mul_le_mul_of_nonneg_right hmin hf1.le
        _ = θ / 2 := by field_simp
    linarith
  have hfb : θ ≤ f b := by
    have h1 := (hf.bounds zero_lt_one hb_gt_one).1
    rw [div_one] at h1
    have hb_bound : 2 * θ ≤ b * f 1 := by
      have hmax : 2 * θ / f 1 ≤ b := le_max_right _ _
      exact (div_le_iff₀ hf1).mp hmax
    linarith
  have hcont : ContinuousOn f (Set.Icc a b) :=
    hf.continuousOn.mono fun x hx ↦ Set.mem_Ioi.mpr (ha_pos.trans_le hx.1)
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  exact ⟨ρ, ha_pos.trans_le hρ_mem.1, hρ_eq⟩

/-- Lower threshold inverse $\rho_- = f^{-1}(\theta_{\mathrm{low}})$ on $(0, \infty)$, returning
`0` if no positive preimage exists. -/
noncomputable def gaugeRhoLow (f : ℝ → ℝ) (θ_low : ℝ) : ℝ := by
  classical
  exact if h : ∃ ρ : ℝ, 0 < ρ ∧ f ρ = θ_low then Classical.choose h else 0

/-- Upper threshold inverse $\rho_+ = f^{-1}(\theta_{\mathrm{high}})$ on $(0, \infty)$, returning
`0` if no positive preimage exists. -/
noncomputable def gaugeRhoHigh (f : ℝ → ℝ) (θ_high : ℝ) : ℝ := by
  classical
  exact if h : ∃ ρ : ℝ, 0 < ρ ∧ f ρ = θ_high then Classical.choose h else 0

/-- Definitional unfolding of `gaugeRhoLow`. -/
theorem gaugeRhoLow_def (f : ℝ → ℝ) (θ_low : ℝ) :
    gaugeRhoLow f θ_low = by
      classical
      exact if h : ∃ ρ : ℝ, 0 < ρ ∧ f ρ = θ_low then Classical.choose h else 0 := rfl

/-- Definitional unfolding of `gaugeRhoHigh`. -/
theorem gaugeRhoHigh_def (f : ℝ → ℝ) (θ_high : ℝ) :
    gaugeRhoHigh f θ_high = by
      classical
      exact if h : ∃ ρ : ℝ, 0 < ρ ∧ f ρ = θ_high then Classical.choose h else 0 := rfl

private lemma gaugeRhoLow_spec {f : ℝ → ℝ} (hf : IsScalingGauge f) {θ_low : ℝ}
    (hθ_low : 0 < θ_low) : 0 < gaugeRhoLow f θ_low ∧ f (gaugeRhoLow f θ_low) = θ_low := by
  classical
  have hex := exists_pos_apply_eq_of_isScalingGauge hf hθ_low
  simpa only [gaugeRhoLow_def, hex, ↓reduceDIte] using Classical.choose_spec hex

private lemma gaugeRhoHigh_spec {f : ℝ → ℝ} (hf : IsScalingGauge f) {θ_high : ℝ}
    (hθ_high : 0 < θ_high) : 0 < gaugeRhoHigh f θ_high ∧ f (gaugeRhoHigh f θ_high) = θ_high := by
  classical
  have hex := exists_pos_apply_eq_of_isScalingGauge hf hθ_high
  simpa only [gaugeRhoHigh_def, hex, ↓reduceDIte] using Classical.choose_spec hex

/-- Positivity of `gaugeRhoLow f θ_low` for a scaling gauge $f$ and $\theta_{\mathrm{low}} > 0$. -/
theorem IsScalingGauge.gaugeRhoLow_pos {f : ℝ → ℝ} (hf : IsScalingGauge f) {θ_low : ℝ}
    (hθ_low : 0 < θ_low) :
    0 < gaugeRhoLow f θ_low :=
  (gaugeRhoLow_spec hf hθ_low).1

/-- Positivity of `gaugeRhoHigh f θ_high` for a scaling gauge $f$ and
$\theta_{\mathrm{high}} > 0$. -/
theorem IsScalingGauge.gaugeRhoHigh_pos {f : ℝ → ℝ} (hf : IsScalingGauge f) {θ_high : ℝ}
    (hθ_high : 0 < θ_high) :
    0 < gaugeRhoHigh f θ_high :=
  (gaugeRhoHigh_spec hf hθ_high).1

/-- Exact evaluation $f(\mathrm{gaugeRhoLow}\ f\ \theta_{\mathrm{low}}) = \theta_{\mathrm{low}}$
for $\theta_{\mathrm{low}} > 0$. -/
theorem IsScalingGauge.apply_gaugeRhoLow {f : ℝ → ℝ} (hf : IsScalingGauge f) {θ_low : ℝ}
    (hθ_low : 0 < θ_low) :
    f (gaugeRhoLow f θ_low) = θ_low :=
  (gaugeRhoLow_spec hf hθ_low).2

/-- Exact evaluation $f(\mathrm{gaugeRhoHigh}\ f\ \theta_{\mathrm{high}}) = \theta_{\mathrm{high}}$
for $\theta_{\mathrm{high}} > 0$. -/
theorem IsScalingGauge.apply_gaugeRhoHigh {f : ℝ → ℝ} (hf : IsScalingGauge f) {θ_high : ℝ}
    (hθ_high : 0 < θ_high) :
    f (gaugeRhoHigh f θ_high) = θ_high :=
  (gaugeRhoHigh_spec hf hθ_high).2

/-- Strict ordering `gaugeRhoLow f θ_low < gaugeRhoHigh f θ_high` whenever
$0 < \theta_{\mathrm{low}} < \theta_{\mathrm{high}}$. -/
theorem IsScalingGauge.gaugeRhoLow_lt_gaugeRhoHigh {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ_low θ_high : ℝ} (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) :
    gaugeRhoLow f θ_low < gaugeRhoHigh f θ_high := by
  have hθ_high : 0 < θ_high := hθ_low.trans hθ
  have hpos_low := hf.gaugeRhoLow_pos hθ_low
  have hpos_high := hf.gaugeRhoHigh_pos hθ_high
  by_contra hge
  push Not at hge
  have hle : f (gaugeRhoHigh f θ_high) ≤ f (gaugeRhoLow f θ_low) :=
    hf.strictMonoOn.monotoneOn hpos_high hpos_low hge
  rw [hf.apply_gaugeRhoLow hθ_low, hf.apply_gaugeRhoHigh hθ_high] at hle
  linarith

/-- For a scaling gauge $f$ and $0 < \theta_{\mathrm{low}} < \theta_{\mathrm{high}}$, the set of
positive step sizes $\rho > 0$ satisfying $\theta_{\mathrm{low}} \le f(\rho) \le
\theta_{\mathrm{high}}$ equals the closed interval
`Set.Icc (gaugeRhoLow f θ_low) (gaugeRhoHigh f θ_high)`. -/
theorem IsScalingGauge.solSet_eq_Icc {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ_low θ_high : ℝ} (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) :
    {ρ ∈ Set.Ioi 0 | θ_low ≤ f ρ ∧ f ρ ≤ θ_high} =
      Set.Icc (gaugeRhoLow f θ_low) (gaugeRhoHigh f θ_high) := by
  have hθ_high : 0 < θ_high := hθ_low.trans hθ
  have hpos_low := hf.gaugeRhoLow_pos hθ_low
  have hpos_high := hf.gaugeRhoHigh_pos hθ_high
  ext ρ
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Icc]
  constructor
  · rintro ⟨hρ, hle_low, hle_high⟩
    constructor
    · by_contra hlt
      push Not at hlt
      have hstrict := hf.strictMonoOn hρ hpos_low hlt
      rw [hf.apply_gaugeRhoLow hθ_low] at hstrict
      linarith
    · by_contra hgt
      push Not at hgt
      have hstrict := hf.strictMonoOn hpos_high hρ hgt
      rw [hf.apply_gaugeRhoHigh hθ_high] at hstrict
      linarith
  · rintro ⟨hle1, hle2⟩
    have hρ : 0 < ρ := hpos_low.trans_le hle1
    refine ⟨hρ, ?_, ?_⟩
    · rw [← hf.apply_gaugeRhoLow hθ_low]
      exact hf.strictMonoOn.monotoneOn hpos_low hρ hle1
    · rw [← hf.apply_gaugeRhoHigh hθ_high]
      exact hf.strictMonoOn.monotoneOn hρ hpos_high hle2

/-- Fourth-power ratio inequality
$\theta_{\mathrm{high}} / \theta_{\mathrm{low}} \le
(\mathrm{gaugeRhoHigh}\ f\ \theta_{\mathrm{high}} /
\mathrm{gaugeRhoLow}\ f\ \theta_{\mathrm{low}})^4$ for $0 < \theta_{\mathrm{low}} <
\theta_{\mathrm{high}}$. -/
theorem IsScalingGauge.div_le_div_pow_four {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ_low θ_high : ℝ} (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) :
    θ_high / θ_low ≤ (gaugeRhoHigh f θ_high / gaugeRhoLow f θ_low) ^ 4 := by
  have hθ_high : 0 < θ_high := hθ_low.trans hθ
  have hpos_low := hf.gaugeRhoLow_pos hθ_low
  have hlt := hf.gaugeRhoLow_lt_gaugeRhoHigh hθ_low hθ
  have hbd := (hf.bounds hpos_low hlt).2
  rw [hf.apply_gaugeRhoLow hθ_low, hf.apply_gaugeRhoHigh hθ_high] at hbd
  exact (div_le_iff₀ hθ_low).mpr hbd

/-- Fourth-root ratio lower bound
$(\theta_{\mathrm{high}} / \theta_{\mathrm{low}})^{1/4} \le
\mathrm{gaugeRhoHigh}\ f\ \theta_{\mathrm{high}} /
\mathrm{gaugeRhoLow}\ f\ \theta_{\mathrm{low}}$ for $0 < \theta_{\mathrm{low}} <
\theta_{\mathrm{high}}$. -/
theorem IsScalingGauge.rpow_quarter_div_le_div {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ_low θ_high : ℝ} (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) :
    (θ_high / θ_low) ^ ((1 : ℝ) / 4) ≤ gaugeRhoHigh f θ_high / gaugeRhoLow f θ_low := by
  have hθ_high : 0 < θ_high := hθ_low.trans hθ
  have hpos_low := hf.gaugeRhoLow_pos hθ_low
  have hpos_high := hf.gaugeRhoHigh_pos hθ_high
  have hpow := hf.div_le_div_pow_four hθ_low hθ
  have hratio_nn : 0 ≤ gaugeRhoHigh f θ_high / gaugeRhoLow f θ_low :=
    div_nonneg hpos_high.le hpos_low.le
  have hrpow := Real.rpow_le_rpow (z := (1 : ℝ) / 4)
    (div_nonneg hθ_high.le hθ_low.le) hpow (by positivity)
  have hsimp :
      ((gaugeRhoHigh f θ_high / gaugeRhoLow f θ_low) ^ 4) ^ ((1 : ℝ) / 4) =
        gaugeRhoHigh f θ_high / gaugeRhoLow f θ_low := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_nn]
    norm_num
  rwa [hsimp] at hrpow

/-- Upper ratio bound
$\mathrm{gaugeRhoHigh}\ f\ \theta_{\mathrm{high}} /
\mathrm{gaugeRhoLow}\ f\ \theta_{\mathrm{low}} \le \theta_{\mathrm{high}} / \theta_{\mathrm{low}}$
for $0 < \theta_{\mathrm{low}} < \theta_{\mathrm{high}}$. -/
theorem IsScalingGauge.div_le_div {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ_low θ_high : ℝ} (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) :
    gaugeRhoHigh f θ_high / gaugeRhoLow f θ_low ≤ θ_high / θ_low := by
  have hθ_high : 0 < θ_high := hθ_low.trans hθ
  have hpos_low := hf.gaugeRhoLow_pos hθ_low
  have hlt := hf.gaugeRhoLow_lt_gaugeRhoHigh hθ_low hθ
  have hbd := (hf.bounds hpos_low hlt).1
  rw [hf.apply_gaugeRhoLow hθ_low, hf.apply_gaugeRhoHigh hθ_high] at hbd
  exact (le_div_iff₀ hθ_low).mpr hbd

/-- Lower bracketing rule for a scaling gauge: if $\rho > 0$ and $f(\rho) < \theta_{\mathrm{low}}$,
then $\rho < \rho_-$ and $\rho_+ \le \rho \theta_{\mathrm{high}} / f(\rho)$. -/
theorem IsScalingGauge.bracket_of_lt {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ_low θ_high : ℝ} (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high)
    {ρ : ℝ} (hρ : 0 < ρ) (hlt : f ρ < θ_low) :
    ρ < gaugeRhoLow f θ_low ∧ gaugeRhoHigh f θ_high ≤ ρ * θ_high / f ρ := by
  have hθ_high : 0 < θ_high := hθ_low.trans hθ
  have hpos_low := hf.gaugeRhoLow_pos hθ_low
  have hlt_rho : ρ < gaugeRhoLow f θ_low := by
    by_contra hge
    push Not at hge
    have hle := hf.strictMonoOn.monotoneOn hpos_low hρ hge
    rw [hf.apply_gaugeRhoLow hθ_low] at hle
    linarith
  refine ⟨hlt_rho, ?_⟩
  have hlt_high : ρ < gaugeRhoHigh f θ_high :=
    hlt_rho.trans (hf.gaugeRhoLow_lt_gaugeRhoHigh hθ_low hθ)
  have hbd := (hf.bounds hρ hlt_high).1
  rw [hf.apply_gaugeRhoHigh hθ_high] at hbd
  have hfρ : 0 < f ρ := hf.pos hρ
  rw [le_div_iff₀ hfρ]
  have hmul := (mul_le_mul_of_nonneg_left hbd hρ.le)
  have hlhs : ρ * (gaugeRhoHigh f θ_high / ρ * f ρ) = gaugeRhoHigh f θ_high * f ρ := by
    have hρ0 : ρ ≠ 0 := hρ.ne'
    field_simp
  linarith

/-- Upper bracketing rule for a scaling gauge: if $\rho > 0$ and $\theta_{\mathrm{high}} < f(\rho)$,
then $\rho \theta_{\mathrm{low}} / f(\rho) \le \rho_-$ and $\rho_+ < \rho$. -/
theorem IsScalingGauge.bracket_of_gt {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ_low θ_high : ℝ} (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high)
    {ρ : ℝ} (hρ : 0 < ρ) (hgt : θ_high < f ρ) :
    ρ * θ_low / f ρ ≤ gaugeRhoLow f θ_low ∧ gaugeRhoHigh f θ_high < ρ := by
  have hθ_high : 0 < θ_high := hθ_low.trans hθ
  have hpos_low := hf.gaugeRhoLow_pos hθ_low
  have hpos_high := hf.gaugeRhoHigh_pos hθ_high
  have hgt_rho : gaugeRhoHigh f θ_high < ρ := by
    by_contra hle
    push Not at hle
    have hmono := hf.strictMonoOn.monotoneOn hρ hpos_high hle
    rw [hf.apply_gaugeRhoHigh hθ_high] at hmono
    linarith
  refine ⟨?_, hgt_rho⟩
  have hlt_low : gaugeRhoLow f θ_low < ρ :=
    (hf.gaugeRhoLow_lt_gaugeRhoHigh hθ_low hθ).trans hgt_rho
  have hbd := (hf.bounds hpos_low hlt_low).1
  rw [hf.apply_gaugeRhoLow hθ_low] at hbd
  have hfρ : 0 < f ρ := hf.pos hρ
  rw [div_le_iff₀ hfρ]
  have hmul := mul_le_mul_of_nonneg_left hbd hpos_low.le
  have hlhs : gaugeRhoLow f θ_low * (ρ / gaugeRhoLow f θ_low * θ_low) = ρ * θ_low := by
    have hlow0 : gaugeRhoLow f θ_low ≠ 0 := hpos_low.ne'
    field_simp
  linarith

/-- Geometric-mean midpoint $\sqrt{p_1 p_2}$ of a bracket pair $p = (p_1, p_2) \in \mathbb{R}^2$. -/
noncomputable def geomBisecMid (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 * p.2)

/-- Definitional unfolding of `geomBisecMid`. -/
theorem geomBisecMid_def (p : ℝ × ℝ) : geomBisecMid p = Real.sqrt (p.1 * p.2) := rfl

@[simp]
theorem geomBisecMid_apply (p : ℝ × ℝ) : geomBisecMid p = Real.sqrt (p.1 * p.2) := rfl

/-- Single step of geometric-mean bisection on a bracket $p = (t_{\mathrm{low}}, t_{\mathrm{high}})$
for target band $[\theta_{\mathrm{low}}, \theta_{\mathrm{high}}]$: replaces the lower endpoint by
`geomBisecMid p` when $f(\mathrm{geomBisecMid}\ p) < \theta_{\mathrm{low}}$, replaces the upper
endpoint by `geomBisecMid p` when $f(\mathrm{geomBisecMid}\ p) > \theta_{\mathrm{high}}$, and
leaves the bracket unchanged once `geomBisecMid p` lies in the target band. -/
noncomputable def geomBisecStep (f : ℝ → ℝ) (θ_low θ_high : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if f (geomBisecMid p) < θ_low then (geomBisecMid p, p.2)
    else if θ_high < f (geomBisecMid p) then (p.1, geomBisecMid p)
    else p

/-- Definitional unfolding of `geomBisecStep`. -/
theorem geomBisecStep_def (f : ℝ → ℝ) (θ_low θ_high : ℝ) (p : ℝ × ℝ) :
    geomBisecStep f θ_low θ_high p = by
      classical
      exact if f (geomBisecMid p) < θ_low then (geomBisecMid p, p.2)
        else if θ_high < f (geomBisecMid p) then (p.1, geomBisecMid p)
        else p := rfl

/-- Evaluation of `geomBisecStep` when $f(\mathrm{geomBisecMid}\ p) < \theta_{\mathrm{low}}$. -/
theorem geomBisecStep_of_lt {f : ℝ → ℝ} {θ_low θ_high : ℝ} {p : ℝ × ℝ}
    (hlt : f (geomBisecMid p) < θ_low) :
    geomBisecStep f θ_low θ_high p = (geomBisecMid p, p.2) := by
  classical
  simp only [geomBisecStep_def, hlt, ↓reduceIte]

/-- Evaluation of `geomBisecStep` when $\theta_{\mathrm{low}} \le \theta_{\mathrm{high}}$ and
$\theta_{\mathrm{high}} < f(\mathrm{geomBisecMid}\ p)$. -/
theorem geomBisecStep_of_gt {f : ℝ → ℝ} {θ_low θ_high : ℝ} {p : ℝ × ℝ}
    (hθ : θ_low ≤ θ_high) (hgt : θ_high < f (geomBisecMid p)) :
    geomBisecStep f θ_low θ_high p = (p.1, geomBisecMid p) := by
  classical
  have hnot_lt : ¬ f (geomBisecMid p) < θ_low := by linarith
  simp only [geomBisecStep_def, hnot_lt, hgt, ↓reduceIte]

/-- Evaluation of `geomBisecStep` when $\theta_{\mathrm{low}} \le f(\mathrm{geomBisecMid}\ p) \le
\theta_{\mathrm{high}}$. -/
theorem geomBisecStep_of_mem_Icc {f : ℝ → ℝ} {θ_low θ_high : ℝ} {p : ℝ × ℝ}
    (hlow : θ_low ≤ f (geomBisecMid p)) (hhigh : f (geomBisecMid p) ≤ θ_high) :
    geomBisecStep f θ_low θ_high p = p := by
  classical
  have hnot_lt : ¬ f (geomBisecMid p) < θ_low := not_lt.mpr hlow
  have hnot_gt : ¬ θ_high < f (geomBisecMid p) := not_lt.mpr hhigh
  simp only [geomBisecStep_def, hnot_lt, hnot_gt, ↓reduceIte]

/-- Finite termination of geometric-mean bisection for any degree-$(1, 4)$ scaling gauge: starting
from any positive bracket $[t_{\mathrm{low}}, t_{\mathrm{high}}]$ containing
$[\mathrm{gaugeRhoLow}\ f\ \theta_{\mathrm{low}},\,
\mathrm{gaugeRhoHigh}\ f\ \theta_{\mathrm{high}}]$, some iterate's geometric-mean midpoint lies in
$(0, \infty)$ and satisfies $\theta_{\mathrm{low}} \le f(\rho_k) \le \theta_{\mathrm{high}}$. -/
theorem IsScalingGauge.exists_geomBisec_hit {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θ_low θ_high t_low t_high : ℝ} (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high)
    (ht_low : 0 < t_low) (hlow : t_low ≤ gaugeRhoLow f θ_low)
    (hhigh : gaugeRhoHigh f θ_high ≤ t_high) :
    ∃ k : ℕ,
      (let ρ_k := geomBisecMid ((geomBisecStep f θ_low θ_high)^[k] (t_low, t_high))
      0 < ρ_k ∧ θ_low ≤ f ρ_k ∧ f ρ_k ≤ θ_high) := by
  classical
  by_contra hno
  set ρ_low := gaugeRhoLow f θ_low
  set ρ_high := gaugeRhoHigh f θ_high
  have hρ_low_pos : 0 < ρ_low := hf.gaugeRhoLow_pos hθ_low
  have hρ_lt : ρ_low < ρ_high := hf.gaugeRhoLow_lt_gaugeRhoHigh hθ_low hθ
  let seq : ℕ → ℝ × ℝ := fun k ↦ (geomBisecStep f θ_low θ_high)^[k] (t_low, t_high)
  have hinv : ∀ k : ℕ,
      (0 < (seq k).1 ∧ (seq k).1 ≤ ρ_low ∧ ρ_high ≤ (seq k).2) ∧
        ((seq k).2 / (seq k).1) ^ (2 ^ k) = t_high / t_low := by
    intro k
    induction k with
    | zero =>
      exact ⟨⟨ht_low, hlow, hhigh⟩, by simp [seq]⟩
    | succ k ih =>
      obtain ⟨⟨ha_pos, ha_le, hb_ge⟩, hpow_eq⟩ := ih
      have hb_pos : 0 < (seq k).2 := (hρ_low_pos.trans hρ_lt).trans_le hb_ge
      have hm_pos : 0 < geomBisecMid (seq k) :=
        Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)
      have hm_sq : (geomBisecMid (seq k)) ^ 2 = (seq k).1 * (seq k).2 :=
        Real.sq_sqrt (mul_pos ha_pos hb_pos).le
      have hstep_seq : seq (k + 1) = geomBisecStep f θ_low θ_high (seq k) :=
        Function.iterate_succ_apply' (geomBisecStep f θ_low θ_high) k (t_low, t_high)
      rw [hstep_seq]
      by_cases hlt_k : f (geomBisecMid (seq k)) < θ_low
      · rw [geomBisecStep_of_lt hlt_k]
        have hm_lt : geomBisecMid (seq k) < ρ_low :=
          (hf.bracket_of_lt hθ_low hθ hm_pos hlt_k).1
        refine ⟨⟨hm_pos, hm_lt.le, hb_ge⟩, ?_⟩
        have hsq_div : ((seq k).2 / geomBisecMid (seq k)) ^ 2 = (seq k).2 / (seq k).1 := by
          rw [div_pow, hm_sq]
          have ha0 : (seq k).1 ≠ 0 := ha_pos.ne'
          have hb0 : (seq k).2 ≠ 0 := hb_pos.ne'
          field_simp
        rw [pow_succ', pow_mul, hsq_div, hpow_eq]
      · have hlow_k : θ_low ≤ f (geomBisecMid (seq k)) := le_of_not_gt hlt_k
        have hgt_k : θ_high < f (geomBisecMid (seq k)) := by
          by_contra hle_k
          push Not at hle_k
          exact hno ⟨k, hm_pos, hlow_k, hle_k⟩
        rw [geomBisecStep_of_gt hθ.le hgt_k]
        have hm_gt : ρ_high < geomBisecMid (seq k) :=
          (hf.bracket_of_gt hθ_low hθ hm_pos hgt_k).2
        refine ⟨⟨ha_pos, ha_le, hm_gt.le⟩, ?_⟩
        have hsq_div : (geomBisecMid (seq k) / (seq k).1) ^ 2 = (seq k).2 / (seq k).1 := by
          rw [div_pow, hm_sq]
          have ha0 : (seq k).1 ≠ 0 := ha_pos.ne'
          field_simp
        rw [pow_succ', pow_mul, hsq_div, hpow_eq]
  have h1_lt : 1 < ρ_high / ρ_low := (one_lt_div hρ_low_pos).mpr hρ_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t_high / t_low) h1_lt
  obtain ⟨⟨ha_pos, ha_le, hb_ge⟩, hpow_eq⟩ := hinv k
  have hratio_le : ρ_high / ρ_low ≤ (seq k).2 / (seq k).1 := by
    calc ρ_high / ρ_low ≤ (seq k).2 / ρ_low :=
          div_le_div_of_nonneg_right hb_ge hρ_low_pos.le
      _ ≤ (seq k).2 / (seq k).1 :=
          div_le_div_of_nonneg_left ((hρ_low_pos.trans hρ_lt).trans_le hb_ge).le ha_pos ha_le
  have hk_le_two_pow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow1 : (ρ_high / ρ_low) ^ k ≤ (ρ_high / ρ_low) ^ (2 ^ k) :=
    pow_le_pow_right₀ h1_lt.le hk_le_two_pow
  have hpow2 : (ρ_high / ρ_low) ^ (2 ^ k) ≤ ((seq k).2 / (seq k).1) ^ (2 ^ k) :=
    pow_le_pow_left₀ (by positivity) hratio_le (2 ^ k)
  linarith [hpow1.trans (hpow2.trans_eq hpow_eq)]

/-- Every quadratic-linear polynomial $\rho \mapsto a \rho^2 + b \rho$ with $a \ge 0$ and $b > 0$
is a degree-$(1, 4)$ scaling gauge on $(0, \infty)$. -/
theorem isScalingGauge_quadLinear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsScalingGauge (fun ρ ↦ a * ρ ^ 2 + b * ρ) := by
  refine ⟨((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_id)).continuousOn, fun ρ hρ ↦ ?_,
      fun μ ρ hμ hμρ ↦ quadLinear_bounds ha hb.le hμ hμρ⟩
  have ha_nn : 0 ≤ a * ρ ^ 2 := mul_nonneg ha (sq_nonneg ρ)
  have hb_pos : 0 < b * ρ := mul_pos hb hρ
  linarith

end ScalingGauge

/-! ### 2. Problem B Solution Interval, Bracketing, and Termination -/

section ProbBGauge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lower Problem B threshold $\rho_-$ satisfying $\psi(\rho_-, z) = \theta_{\mathrm{low}}$. -/
noncomputable def probBRhoLow (T : H → Set H) (a b θ_low : ℝ) (z : H) : ℝ :=
  gaugeRhoLow (fun ρ ↦ probBTestFun T a b ρ z) θ_low

/-- Upper Problem B threshold $\rho_+$ satisfying $\psi(\rho_+, z) = \theta_{\mathrm{high}}$. -/
noncomputable def probBRhoHigh (T : H → Set H) (a b θ_high : ℝ) (z : H) : ℝ :=
  gaugeRhoHigh (fun ρ ↦ probBTestFun T a b ρ z) θ_high

/-- Definitional unfolding of `probBRhoLow`. -/
theorem probBRhoLow_def (T : H → Set H) (a b θ_low : ℝ) (z : H) :
    probBRhoLow T a b θ_low z = gaugeRhoLow (fun ρ ↦ probBTestFun T a b ρ z) θ_low := rfl

/-- Definitional unfolding of `probBRhoHigh`. -/
theorem probBRhoHigh_def (T : H → Set H) (a b θ_high : ℝ) (z : H) :
    probBRhoHigh T a b θ_high z = gaugeRhoHigh (fun ρ ↦ probBTestFun T a b ρ z) θ_high := rfl

section Complete

variable [CompleteSpace H]

/-- For a maximally monotone operator $T$ on a real Hilbert space and any $a, b \in \mathbb{R}$ and
$z \in H$, the Problem B test function $\rho \mapsto \psi(\rho, z)$ is continuous on $(0, \infty)$.
-/
theorem continuousOn_probBTestFun {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    (a b : ℝ) (z : H) :
    ContinuousOn (fun ρ ↦ probBTestFun T a b ρ z) (Set.Ioi 0) :=
  (((continuous_const.mul (continuous_id.pow 2)).add
    (continuous_const.mul continuous_id)).continuousOn).add
      ((continuousOn_resDisplacement hT z).pow 2)

/-- For a maximally monotone operator $T$ on a real Hilbert space and any $a, b \in \mathbb{R}$ and
$z \in H$, $\lim_{\rho \to 0^+} \psi(\rho, z) = 0$. -/
theorem tendsto_probBTestFun_nhdsGT_zero {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) (a b : ℝ) (z : H) :
    Tendsto (fun ρ ↦ probBTestFun T a b ρ z) (𝓝[>] 0) (𝓝 0) := by
  have hpoly : Tendsto (fun ρ : ℝ ↦ a * ρ ^ 2 + b * ρ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ρ : ℝ ↦ a * ρ ^ 2 + b * ρ) (𝓝 0) (𝓝 (a * 0 ^ 2 + b * 0)) :=
      ((continuous_const.mul (continuous_id.pow 2)).add
        (continuous_const.mul continuous_id)).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hdisp : Tendsto (fun ρ ↦ (resDisplacement T ρ z) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_resDisplacement_nhdsGT_zero hT z).pow 2
  simpa [probBTestFun_def] using hpoly.add hdisp

/-- For a maximally monotone operator $T$ on a real Hilbert space, $a, b \ge 0$, and
$z \notin \mathrm{zer}(T)$, `fun ρ ↦ probBTestFun T a b ρ z` is a degree-$(1, 4)$ scaling gauge. -/
theorem isScalingGauge_probBTestFun {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {z : H} (hz : z ∉ MonotoneOperator.zeroSet T) :
    IsScalingGauge (fun ρ ↦ probBTestFun T a b ρ z) := by
  refine ⟨continuousOn_probBTestFun hT a b z, fun ρ hρ ↦ ?_,
    fun μ ρ hμ hμρ ↦ probBTestFun_bounds hT ha hb hμ hμρ z⟩
  dsimp only
  rw [probBTestFun_def]
  have ha_nn : 0 ≤ a * ρ ^ 2 := mul_nonneg ha (sq_nonneg ρ)
  have hb_nn : 0 ≤ b * ρ := mul_nonneg hb hρ.le
  have hφ_pos : 0 < resDisplacement T ρ z := (resDisplacement_pos_iff hT hρ).mpr hz
  have hφ_sq : 0 < (resDisplacement T ρ z) ^ 2 := sq_pos_of_pos hφ_pos
  linarith

/-- For a maximally monotone operator $T$ on a real Hilbert space, $a \ge 0$, $b > 0$, and any
$z \in H$ (even when $0 \in T(z)$), `fun ρ ↦ probBTestFun T a b ρ z` is a degree-$(1, 4)$ scaling
gauge. -/
theorem isScalingGauge_probBTestFun_of_b_pos {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : H) :
    IsScalingGauge (fun ρ ↦ probBTestFun T a b ρ z) := by
  refine ⟨continuousOn_probBTestFun hT a b z, fun ρ hρ ↦ ?_,
    fun μ ρ hμ hμρ ↦ probBTestFun_bounds hT ha hb.le hμ hμρ z⟩
  dsimp only
  rw [probBTestFun_def]
  have ha_nn : 0 ≤ a * ρ ^ 2 := mul_nonneg ha (sq_nonneg ρ)
  have hb_pos : 0 < b * ρ := mul_pos hb hρ
  have hφ_nn : 0 ≤ (resDisplacement T ρ z) ^ 2 := sq_nonneg _
  linarith

/-- For maximally monotone $T$, $a, b \ge 0$, $z \notin \mathrm{zer}(T)$, and $\rho > 0$,
`probBTestFun T a b ρ z` is strictly positive. -/
theorem probBTestFun_pos {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {z : H} (hz : z ∉ MonotoneOperator.zeroSet T)
    {ρ : ℝ} (hρ : 0 < ρ) :
    0 < probBTestFun T a b ρ z :=
  (isScalingGauge_probBTestFun hT ha hb hz).pos hρ

/-- For maximally monotone $T$, $a, b \ge 0$, and $z \notin \mathrm{zer}(T)$,
$\rho \mapsto \psi(\rho, z)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_probBTestFun {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {z : H} (hz : z ∉ MonotoneOperator.zeroSet T) :
    StrictMonoOn (fun ρ ↦ probBTestFun T a b ρ z) (Set.Ioi 0) :=
  (isScalingGauge_probBTestFun hT ha hb hz).strictMonoOn

/-- For maximally monotone $T$, $a, b \ge 0$, and $z \notin \mathrm{zer}(T)$,
$\lim_{\rho \to +\infty} \psi(\rho, z) = +\infty$. -/
theorem tendsto_probBTestFun_atTop {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {z : H} (hz : z ∉ MonotoneOperator.zeroSet T) :
    Tendsto (fun ρ ↦ probBTestFun T a b ρ z) atTop atTop :=
  (isScalingGauge_probBTestFun hT ha hb hz).tendsto_atTop

/-- Closed-interval characterization and fourth-root ratio bound for Problem B: for maximally
monotone $T$, $a, b \ge 0$, $z \notin \mathrm{zer}(T)$, and $0 < \theta_{\mathrm{low}} <
\theta_{\mathrm{high}}$, the endpoints `probBRhoLow` and `probBRhoHigh` satisfy
$0 < \rho_- < \rho_+$, $\psi(\rho_-, z) = \theta_{\mathrm{low}}$,
$\psi(\rho_+, z) = \theta_{\mathrm{high}}$, the solution set `{ρ | IsProbBSol ... ρ}` equals
`Set.Icc ρ_- ρ_+`, and $(\theta_{\mathrm{high}} / \theta_{\mathrm{low}})^{1/4} \le
\rho_+ / \rho_-$. -/
theorem probB_interval_spec {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {a b θ_low θ_high : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z : H} (hz : z ∉ MonotoneOperator.zeroSet T)
    (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) :
    0 < probBRhoLow T a b θ_low z ∧
      probBRhoLow T a b θ_low z < probBRhoHigh T a b θ_high z ∧
      probBTestFun T a b (probBRhoLow T a b θ_low z) z = θ_low ∧
      probBTestFun T a b (probBRhoHigh T a b θ_high z) z = θ_high ∧
      {ρ : ℝ | IsProbBSol T a b θ_low θ_high z ρ} =
        Set.Icc (probBRhoLow T a b θ_low z) (probBRhoHigh T a b θ_high z) ∧
      (θ_high / θ_low) ^ ((1 : ℝ) / 4) ≤
        probBRhoHigh T a b θ_high z / probBRhoLow T a b θ_low z := by
  have hf := isScalingGauge_probBTestFun hT ha hb hz
  have hθ_high : 0 < θ_high := hθ_low.trans hθ
  refine ⟨hf.gaugeRhoLow_pos hθ_low, hf.gaugeRhoLow_lt_gaugeRhoHigh hθ_low hθ,
    hf.apply_gaugeRhoLow hθ_low, hf.apply_gaugeRhoHigh hθ_high, ?_,
    hf.rpow_quarter_div_le_div hθ_low hθ⟩
  rw [probBRhoLow_def, probBRhoHigh_def, ← hf.solSet_eq_Icc hθ_low hθ]
  ext ρ
  simp

/-- Lower bracketing rule for Problem B: if $\rho > 0$ and $\psi(\rho, z) < \theta_{\mathrm{low}}$,
then $\rho < \rho_-$ and $\rho_+ \le \rho \theta_{\mathrm{high}} / \psi(\rho, z)$. -/
theorem probB_bracket_of_lt {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {a b θ_low θ_high : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z : H} (hz : z ∉ MonotoneOperator.zeroSet T)
    (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) {ρ : ℝ} (hρ : 0 < ρ)
    (hlt : probBTestFun T a b ρ z < θ_low) :
    ρ < probBRhoLow T a b θ_low z ∧
      probBRhoHigh T a b θ_high z ≤ ρ * θ_high / probBTestFun T a b ρ z :=
  (isScalingGauge_probBTestFun hT ha hb hz).bracket_of_lt hθ_low hθ hρ hlt

/-- Upper bracketing rule for Problem B: if $\rho > 0$ and
$\theta_{\mathrm{high}} < \psi(\rho, z)$, then
$\rho \theta_{\mathrm{low}} / \psi(\rho, z) \le \rho_-$ and $\rho_+ < \rho$. -/
theorem probB_bracket_of_gt {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {a b θ_low θ_high : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z : H} (hz : z ∉ MonotoneOperator.zeroSet T)
    (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) {ρ : ℝ} (hρ : 0 < ρ)
    (hgt : θ_high < probBTestFun T a b ρ z) :
    ρ * θ_low / probBTestFun T a b ρ z ≤ probBRhoLow T a b θ_low z ∧
      probBRhoHigh T a b θ_high z < ρ :=
  (isScalingGauge_probBTestFun hT ha hb hz).bracket_of_gt hθ_low hθ hρ hgt

/-- Finite termination of geometric-mean bisection for Problem B on any positive bracket
$[t_{\mathrm{low}}, t_{\mathrm{high}}]$ containing $[\rho_-, \rho_+]$. -/
theorem probB_exists_geomBisec_hit {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {a b θ_low θ_high t_low t_high : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z : H} (hz : z ∉ MonotoneOperator.zeroSet T)
    (hθ_low : 0 < θ_low) (hθ : θ_low < θ_high) (ht_low : 0 < t_low)
    (hlow : t_low ≤ probBRhoLow T a b θ_low z)
    (hhigh : probBRhoHigh T a b θ_high z ≤ t_high) :
    ∃ k : ℕ,
      IsProbBSol T a b θ_low θ_high z
        (geomBisecMid
          ((geomBisecStep (fun ρ ↦ probBTestFun T a b ρ z) θ_low θ_high)^[k] (t_low, t_high))) :=
  (isScalingGauge_probBTestFun hT ha hb hz).exists_geomBisec_hit hθ_low hθ ht_low hlow hhigh

end Complete

end ProbBGauge

end Papers.arxiv_2208_10680

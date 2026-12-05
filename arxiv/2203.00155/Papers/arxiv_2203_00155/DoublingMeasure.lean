module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilqar Ramazanli, "Performance of
   Distribution Regression with Doubling Measure under the seek of Closest Point",
   arXiv:2203.00155 (v1), https://arxiv.org/abs/2203.00155. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Doubling Measures and Dyadic Ball Bounds

This module formalizes the doubling measure dimension predicate `HasDoublingDimension` for a
measure `Ψ` on a pseudometric space `Ω`: for every center `s : Ω`, radius `r > 0`, and scale
factor `0 < ε ≤ 1`,
$$\Psi(\overline{B}(s, r)) \le (1 / \varepsilon)^d \, \Psi(\overline{B}(s, \varepsilon r)).$$
In addition to the real-valued quotient equivalence (`hasDoublingDimension_iff_div_le`) and
exponent monotonicity (`HasDoublingDimension.mono`), we establish:
- nonnegativity of the doubling dimension (`HasDoublingDimension.nonneg_of_measure_closedBall_one`)
  when `Ψ` is a probability measure normalized by `Ψ (Metric.closedBall s 1) = 1`;
- the dyadic lower bound
  `ENNReal.ofReal ((1 / 2 : ℝ) ^ (i * d)) ≤ Ψ (Metric.closedBall s ((1 / 2 : ℝ) ^ i))`
  in both `ℝ≥0∞` and `Ψ.real` forms (`HasDoublingDimension.measure_closedBall_inv_two_pow_ge`,
  `HasDoublingDimension.measureReal_closedBall_inv_two_pow_ge`);
- vanishing of positive-radius metric spheres (`HasDoublingDimension.measure_sphere_eq_zero`),
  equality of open and closed ball measures (`HasDoublingDimension.measure_ball_eq_closedBall`),
  and equivalence with the open-ball doubling inequality (`hasDoublingDimension_iff_ball`);
- the nontriviality dimension lower bound `1 ≤ d` when two distinct points carry positive local
  mass (`HasDoublingDimension.one_le_of_exists_dist_pos`,
  `HasDoublingDimension.one_le_of_support_nontrivial`);
- the bridge to globally closed-ball doubling metric measures
  (`HasDoublingDimension.toIsDoublingMetricMeasureWith`,
  `HasDoublingDimension.toIsDoublingMetricMeasure`).

## Main declarations

- `HasDoublingDimension`, `hasDoublingDimension_def`, `hasDoublingDimension_iff`,
  `hasDoublingDimension_iff_div_le`.
- `HasDoublingDimension.mono`, `HasDoublingDimension.nonneg_of_measure_closedBall_one`,
  `HasDoublingDimension.measure_closedBall_inv_two_pow_ge`,
  `HasDoublingDimension.measureReal_closedBall_inv_two_pow_ge`.
- `HasDoublingDimension.measure_ball_eq_closedBall`,
  `HasDoublingDimension.measure_sphere_eq_zero`, `hasDoublingDimension_iff_ball`.
- `HasDoublingDimension.measure_closedBall_pos`,
  `HasDoublingDimension.toIsDoublingMetricMeasureWith`,
  `HasDoublingDimension.toIsDoublingMetricMeasure`,
  `HasDoublingDimension.toIsDoublingMetricMeasureWith_of_closedBall_one`,
  `HasDoublingDimension.toIsDoublingMetricMeasure_of_closedBall_one`.
- `HasDoublingDimension.one_le_of_exists_dist_pos`,
  `HasDoublingDimension.one_le_of_support_nontrivial`.

## Source correspondence

- `arXiv:2203.00155v1` (`main.tex`, Section `Preliminaries`):
  `HasDoublingDimension`, `hasDoublingDimension_def`, `hasDoublingDimension_iff`,
  `hasDoublingDimension_iff_div_le`, `HasDoublingDimension.mono`,
  `HasDoublingDimension.nonneg_of_measure_closedBall_one`.
- `arXiv:2203.00155v1` (`main.tex`, Section `Main Results`, proof of
  the expected closest-point distance bound):
  `HasDoublingDimension.measure_closedBall_inv_two_pow_ge`,
  `HasDoublingDimension.measureReal_closedBall_inv_two_pow_ge`.
- Metric measure space consequences and compatibility with `MeasureTheory.IsDoublingMetricMeasure`:
  `HasDoublingDimension.measure_ball_eq_closedBall`,
  `HasDoublingDimension.measure_sphere_eq_zero`, `hasDoublingDimension_iff_ball`,
  `HasDoublingDimension.measure_closedBall_pos`,
  `HasDoublingDimension.toIsDoublingMetricMeasureWith`,
  `HasDoublingDimension.toIsDoublingMetricMeasure`,
  `HasDoublingDimension.one_le_of_exists_dist_pos`,
  `HasDoublingDimension.one_le_of_support_nontrivial`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00155

private lemma tendsto_ennreal_ofReal_rpow_of_nonneg {f : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hf_ge : ∀ n : ℕ, 1 ≤ f n) (hf_tend : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((f n) ^ d)) atTop (𝓝 1) := by
  obtain ⟨k, hk⟩ := exists_nat_ge d
  have hlow : ∀ n : ℕ, (1 : ℝ) ≤ (f n) ^ d := fun n ↦
    Real.one_le_rpow (hf_ge n) hd
  have hhigh : ∀ n : ℕ, (f n) ^ d ≤ (f n) ^ k := fun n ↦ by
    rw [← Real.rpow_natCast (f n) k]
    exact Real.rpow_le_rpow_of_exponent_le (hf_ge n) hk
  have htend_pow : Tendsto (fun n : ℕ ↦ (f n) ^ k) atTop (𝓝 1) := by
    simpa only [one_pow] using hf_tend.pow k
  have hrpow : Tendsto (fun n : ℕ ↦ (f n) ^ d) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_pow
      (Eventually.of_forall hlow) (Eventually.of_forall hhigh)
  have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((f n) ^ d))
      atTop (𝓝 (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto 1).comp hrpow
  rwa [ENNReal.ofReal_one] at hof

/-- A measure `Ψ` on a pseudometric space `Ω` has *doubling dimension* `d : ℝ` if for every
center `s : Ω`, radius `0 < r`, and scale factor `0 < ε ≤ 1`,
`Ψ (Metric.closedBall s r) ≤ ENNReal.ofReal ((1 / ε) ^ d) * Ψ (Metric.closedBall s (ε * r))`. -/
def HasDoublingDimension {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (Ψ : Measure Ω) (d : ℝ) : Prop :=
  ∀ (s : Ω) {r ε : ℝ}, 0 < r → 0 < ε → ε ≤ 1 →
    Ψ (Metric.closedBall s r) ≤ ENNReal.ofReal ((1 / ε) ^ d) * Ψ (Metric.closedBall s (ε * r))

/-- Definitional unfolding of `HasDoublingDimension`. -/
lemma hasDoublingDimension_def {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (Ψ : Measure Ω) (d : ℝ) :
    HasDoublingDimension Ψ d =
      (∀ (s : Ω) {r ε : ℝ}, 0 < r → 0 < ε → ε ≤ 1 →
        Ψ (Metric.closedBall s r) ≤
          ENNReal.ofReal ((1 / ε) ^ d) * Ψ (Metric.closedBall s (ε * r))) :=
  rfl

/-- Defining characterization of `HasDoublingDimension`. -/
@[simp, grind =]
lemma hasDoublingDimension_iff {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {Ψ : Measure Ω} {d : ℝ} :
    HasDoublingDimension Ψ d ↔
      ∀ (s : Ω) {r ε : ℝ}, 0 < r → 0 < ε → ε ≤ 1 →
        Ψ (Metric.closedBall s r) ≤
          ENNReal.ofReal ((1 / ε) ^ d) * Ψ (Metric.closedBall s (ε * r)) :=
  Iff.rfl

/-- For a finite measure `Ψ` assigning positive measure to every closed ball of positive radius,
`HasDoublingDimension Ψ d` is equivalent to the real-valued ratio bound
`Ψ.real (Metric.closedBall s r) / Ψ.real (Metric.closedBall s (ε * r)) ≤ (1 / ε) ^ d`. -/
theorem hasDoublingDimension_iff_div_le {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (Ψ : Measure Ω) [IsFiniteMeasure Ψ]
    (hpos : ∀ (s : Ω) {r : ℝ}, 0 < r → 0 < Ψ (Metric.closedBall s r)) (d : ℝ) :
    HasDoublingDimension Ψ d ↔
      ∀ (s : Ω) {r ε : ℝ}, 0 < r → 0 < ε → ε ≤ 1 →
        Ψ.real (Metric.closedBall s r) / Ψ.real (Metric.closedBall s (ε * r)) ≤
          (1 / ε) ^ d := by
  rw [hasDoublingDimension_iff]
  refine forall_congr' fun s ↦ forall_congr' fun r ↦ forall_congr' fun ε ↦
    forall_congr' fun hr ↦ forall_congr' fun hε ↦ forall_congr' fun _ ↦ ?_
  have hεr_pos : 0 < ε * r := mul_pos hε hr
  have hb_pos : 0 < Ψ.real (Metric.closedBall s (ε * r)) :=
    ENNReal.toReal_pos (hpos s hεr_pos).ne' (measure_ne_top Ψ _)
  have hrpow_nonneg : 0 ≤ (1 / ε) ^ d := by positivity
  constructor
  · intro hle
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Ψ _)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrpow_nonneg] at htoReal
    exact (div_le_iff₀ hb_pos).mpr htoReal
  · intro hdiv
    have hmul : Ψ.real (Metric.closedBall s r) ≤
        (1 / ε) ^ d * Ψ.real (Metric.closedBall s (ε * r)) :=
      (div_le_iff₀ hb_pos).mp hdiv
    simp only [Measure.real] at hmul ⊢
    have hof := ENNReal.ofReal_le_ofReal hmul
    rwa [ENNReal.ofReal_toReal (measure_ne_top Ψ _),
      ENNReal.ofReal_mul hrpow_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top Ψ _)] at hof

namespace HasDoublingDimension

/-- Monotonicity of `HasDoublingDimension` in the doubling dimension exponent `d`. -/
theorem mono {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] {Ψ : Measure Ω}
    {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) (h : HasDoublingDimension Ψ d₁) :
    HasDoublingDimension Ψ d₂ := by
  rw [hasDoublingDimension_iff] at h ⊢
  intro s r ε hr hε hε1
  have hbase : 1 ≤ 1 / ε := one_le_one_div hε hε1
  have hrpow : (1 / ε) ^ d₁ ≤ (1 / ε) ^ d₂ :=
    Real.rpow_le_rpow_of_exponent_le hbase hd
  exact (h s hr hε hε1).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hrpow) _)

/-- For a probability measure `Ψ` having doubling dimension `d` and at least one point `s` with
`Ψ (Metric.closedBall s 1) = 1`, the doubling dimension satisfies `0 ≤ d`. -/
theorem nonneg_of_measure_closedBall_one {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ} (h : HasDoublingDimension Ψ d)
    (hs : ∃ s : Ω, Ψ (Metric.closedBall s 1) = 1) : 0 ≤ d := by
  obtain ⟨s, hs1⟩ := hs
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) := by
    calc (1 : ℝ≥0∞)
      _ = Ψ (Metric.closedBall s 1) := hs1.symm
      _ ≤ ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ d) * Ψ (Metric.closedBall s ((1 / 2 : ℝ) * 1)) :=
          h s zero_lt_one (by norm_num) (by norm_num)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * 1 := by
          rw [one_div_one_div]
          exact mul_le_mul_right prob_le_one _
      _ = ENNReal.ofReal ((2 : ℝ) ^ d) := mul_one _
  have hreal : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
    have hof : ENNReal.ofReal 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ d) := by simpa using hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
  by_contra hd_lt
  push Not at hd_lt
  have hlt : (2 : ℝ) ^ d < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hd_lt
  linarith

/-- Dyadic lower bound on closed-ball measures in `ℝ≥0∞`: if `Ψ` has doubling dimension `d ≥ 0`
and `Ψ (Metric.closedBall s 1) = 1`, then
`ENNReal.ofReal ((1 / 2 : ℝ) ^ (i * d)) ≤ Ψ (Metric.closedBall s ((1 / 2 : ℝ) ^ i))`
for all `i : ℕ`. -/
theorem measure_closedBall_inv_two_pow_ge {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {Ψ : Measure Ω} {d : ℝ} (h : HasDoublingDimension Ψ d) (hd : 0 ≤ d) {s : Ω}
    (hs : Ψ (Metric.closedBall s 1) = 1) (i : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ ((i : ℝ) * d)) ≤
      Ψ (Metric.closedBall s ((1 / 2 : ℝ) ^ i)) := by
  have hε_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
  have hε_le : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hdoub : (1 : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 / ((1 / 2 : ℝ) ^ i)) ^ d) *
        Ψ (Metric.closedBall s ((1 / 2 : ℝ) ^ i)) := by
    simpa [hs, mul_one] using h s zero_lt_one hε_pos hε_le
  have hpow_eq : (1 / ((1 / 2 : ℝ) ^ i)) ^ d = (2 : ℝ) ^ ((i : ℝ) * d) := by
    rw [one_div_pow, one_div_div, div_one, ← Real.rpow_natCast (2 : ℝ) i,
      ← Real.rpow_mul (by norm_num)]
  have hinv_eq : (1 / 2 : ℝ) ^ ((i : ℝ) * d) = ((2 : ℝ) ^ ((i : ℝ) * d))⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
  set c : ℝ := (2 : ℝ) ^ ((i : ℝ) * d)
  have hid_nonneg : 0 ≤ (i : ℝ) * d := mul_nonneg (Nat.cast_nonneg i) hd
  have hc_pos : 0 < c := zero_lt_one.trans_le (Real.one_le_rpow one_le_two hid_nonneg)
  have hcancel : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one]
  calc ENNReal.ofReal ((1 / 2 : ℝ) ^ ((i : ℝ) * d))
    _ = ENNReal.ofReal c⁻¹ * 1 := by rw [hinv_eq, mul_one]
    _ ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * Ψ (Metric.closedBall s ((1 / 2 : ℝ) ^ i))) := by
        rw [hpow_eq] at hdoub
        exact mul_le_mul_right hdoub _
    _ = Ψ (Metric.closedBall s ((1 / 2 : ℝ) ^ i)) := by
        rw [← mul_assoc, hcancel, one_mul]

/-- Dyadic lower bound on real-valued closed-ball measures `Ψ.real`: if `Ψ` is a finite measure
with doubling dimension `d ≥ 0` and `Ψ (Metric.closedBall s 1) = 1`, then
`(1 / 2 : ℝ) ^ (i * d) ≤ Ψ.real (Metric.closedBall s ((1 / 2 : ℝ) ^ i))` for all `i : ℕ`. -/
theorem measureReal_closedBall_inv_two_pow_ge {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] {Ψ : Measure Ω} [IsFiniteMeasure Ψ] {d : ℝ}
    (h : HasDoublingDimension Ψ d) (hd : 0 ≤ d) {s : Ω}
    (hs : Ψ (Metric.closedBall s 1) = 1) (i : ℕ) :
    (1 / 2 : ℝ) ^ ((i : ℝ) * d) ≤ Ψ.real (Metric.closedBall s ((1 / 2 : ℝ) ^ i)) := by
  have hle := h.measure_closedBall_inv_two_pow_ge hd hs i
  have htoReal := ENNReal.toReal_mono (measure_ne_top Ψ _) hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- For a measure `Ψ` having doubling dimension `d ≥ 0`, every positive-radius open ball and
closed ball centered at the same point have equal `Ψ`-measure. -/
theorem measure_ball_eq_closedBall {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {Ψ : Measure Ω} {d : ℝ} (h : HasDoublingDimension Ψ d)
    (hd : 0 ≤ d) (s : Ω) {r : ℝ} (hr : 0 < r) :
    Ψ (Metric.ball s r) = Ψ (Metric.closedBall s r) := by
  refine le_antisymm (measure_mono Metric.ball_subset_closedBall) ?_
  let ε : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by
    have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    dsimp only [ε]
    linarith
  have hε_lt : ∀ n : ℕ, ε n < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [ε]
    linarith
  have hmono : Monotone (fun n : ℕ ↦ Metric.closedBall s (ε n * r)) := fun m n hmn ↦ by
    refine Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right ?_ hr.le)
    have hle_inv : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    dsimp only [ε]
    linarith
  have hunion : (⋃ n : ℕ, Metric.closedBall s (ε n * r)) = Metric.ball s r := by
    ext y
    simp only [mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (mul_lt_of_lt_one_left hr (hε_lt n))
    · intro hy
      have htend : Tendsto (fun n : ℕ ↦ ε n * r) atTop (𝓝 r) := by
        have h1 : Tendsto ε atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [ε] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        simpa using h1.mul_const r
      obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hy)).exists
      exact ⟨n, hn.le⟩
  have htend_ball : Tendsto (fun n : ℕ ↦ Ψ (Metric.closedBall s (ε n * r)))
      atTop (𝓝 (Ψ (Metric.ball s r))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have htend_rhs : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((1 / ε n) ^ d) * Ψ (Metric.closedBall s (ε n * r)))
      atTop (𝓝 (Ψ (Metric.ball s r))) := by
    have h1 : Tendsto ε atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [ε] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ε n) atTop (𝓝 1) := by
      have hd_div := (tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero
      simpa only [Pi.div_def, one_div_one] using hd_div
    have hcoeff := tendsto_ennreal_ofReal_rpow_of_nonneg hd
      (fun n ↦ one_le_one_div (hε_pos n) (hε_lt n).le) hdiv
    have hmul := ENNReal.Tendsto.mul hcoeff (Or.inl one_ne_zero)
      htend_ball (Or.inr ENNReal.one_ne_top)
    simpa [one_mul] using hmul
  exact ge_of_tendsto htend_rhs (Eventually.of_forall fun n ↦
    h s hr (hε_pos n) (hε_lt n).le)

/-- For a finite measure `Ψ` on a pseudometric space with measurable open sets having doubling
dimension `d ≥ 0`, every positive-radius metric sphere `Metric.closedBall s r \ Metric.ball s r`
has `Ψ`-measure zero. -/
theorem measure_sphere_eq_zero {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsFiniteMeasure Ψ] {d : ℝ}
    (h : HasDoublingDimension Ψ d) (hd : 0 ≤ d) (s : Ω) {r : ℝ} (hr : 0 < r) :
    Ψ (Metric.closedBall s r \ Metric.ball s r) = 0 := by
  rw [measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet
    (measure_ne_top Ψ _), h.measure_ball_eq_closedBall hd s hr, tsub_self]

end HasDoublingDimension

/-- For a measure `Ψ` and `d ≥ 0`, `HasDoublingDimension Ψ d` is equivalent to the corresponding
doubling inequality on open balls `Metric.ball`. -/
theorem hasDoublingDimension_iff_ball {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (Ψ : Measure Ω) {d : ℝ} (hd : 0 ≤ d) :
    HasDoublingDimension Ψ d ↔
      ∀ (s : Ω) {r ε : ℝ}, 0 < r → 0 < ε → ε ≤ 1 →
        Ψ (Metric.ball s r) ≤ ENNReal.ofReal ((1 / ε) ^ d) * Ψ (Metric.ball s (ε * r)) := by
  constructor
  · intro h s r ε hr hε hε1
    rw [h.measure_ball_eq_closedBall hd s hr,
      h.measure_ball_eq_closedBall hd s (mul_pos hε hr)]
    exact h s hr hε hε1
  · intro hball
    have hclosed_le : ∀ (s : Ω) {r : ℝ}, 0 < r →
        Ψ (Metric.closedBall s r) ≤ Ψ (Metric.ball s r) := by
      intro s r hr
      let t : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
      have ht_gt : ∀ n : ℕ, 1 < t n := fun n ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        dsimp only [t]
        linarith
      have hbound : ∀ n : ℕ, Ψ (Metric.closedBall s r) ≤
          ENNReal.ofReal ((t n) ^ d) * Ψ (Metric.ball s r) := fun n ↦ by
        have htn_pos : 0 < t n := zero_lt_one.trans (ht_gt n)
        have hsub : Metric.closedBall s r ⊆ Metric.ball s (t n * r) :=
          Metric.closedBall_subset_ball (lt_mul_of_one_lt_left hr (ht_gt n))
        have hε_pos : 0 < 1 / t n := by positivity
        have hε_le : 1 / t n ≤ 1 := div_le_one_of_le₀ (ht_gt n).le htn_pos.le
        have hstep := hball s (mul_pos htn_pos hr) hε_pos hε_le
        have hrad : (1 / t n) * (t n * r) = r := by field_simp
        rw [one_div_one_div, hrad] at hstep
        exact (measure_mono hsub).trans hstep
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((t n) ^ d) * Ψ (Metric.ball s r))
          atTop (𝓝 (Ψ (Metric.ball s r))) := by
        have ht_tend : Tendsto t atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [t] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        have hcoeff := tendsto_ennreal_ofReal_rpow_of_nonneg hd
          (fun n ↦ (ht_gt n).le) ht_tend
        have hmul := ENNReal.Tendsto.mul hcoeff (Or.inl one_ne_zero)
          (tendsto_const_nhds (x := Ψ (Metric.ball s r))) (Or.inr ENNReal.one_ne_top)
        simpa [one_mul] using hmul
      exact ge_of_tendsto htend (Eventually.of_forall hbound)
    rw [hasDoublingDimension_iff]
    intro s r ε hr hε hε1
    calc Ψ (Metric.closedBall s r)
      _ ≤ Ψ (Metric.ball s r) := hclosed_le s hr
      _ ≤ ENNReal.ofReal ((1 / ε) ^ d) * Ψ (Metric.ball s (ε * r)) :=
          hball s hr hε hε1
      _ ≤ ENNReal.ofReal ((1 / ε) ^ d) * Ψ (Metric.closedBall s (ε * r)) :=
          mul_le_mul_right (measure_mono Metric.ball_subset_closedBall) _

namespace HasDoublingDimension

/-- If `Ψ` has doubling dimension `d` and assigns measure `1` to every closed ball of radius `1`,
then every closed ball of positive radius has strictly positive `Ψ`-measure. -/
theorem measure_closedBall_pos {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {Ψ : Measure Ω} {d : ℝ} (h : HasDoublingDimension Ψ d)
    (h1 : ∀ x : Ω, Ψ (Metric.closedBall x 1) = 1) (x : Ω) {r : ℝ} (hr : 0 < r) :
    0 < Ψ (Metric.closedBall x r) := by
  by_cases hr1 : 1 ≤ r
  · have hsub : Metric.closedBall x 1 ⊆ Metric.closedBall x r :=
      Metric.closedBall_subset_closedBall hr1
    have hle : (1 : ℝ≥0∞) ≤ Ψ (Metric.closedBall x r) := by
      simpa [h1 x] using measure_mono (μ := Ψ) hsub
    exact zero_lt_one.trans_le hle
  · push Not at hr1
    have hdoub : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 / r) ^ d) * Ψ (Metric.closedBall x r) := by
      simpa [h1 x, mul_one] using h x zero_lt_one hr hr1.le
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    rw [hzero, mul_zero] at hdoub
    exact one_ne_zero (le_antisymm hdoub zero_le)

/-- Any finite measure `Ψ` having doubling dimension `d ≥ 0` and assigning positive measure to
every positive-radius closed ball is a globally closed-ball doubling metric measure with constant
`(2 : ℝ) ^ d`. -/
theorem toIsDoublingMetricMeasureWith {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {Ψ : Measure Ω} [IsFiniteMeasure Ψ] {d : ℝ} (h : HasDoublingDimension Ψ d) (hd : 0 ≤ d)
    (hpos : ∀ (x : Ω) {r : ℝ}, 0 < r → 0 < Ψ (Metric.closedBall x r)) :
    MeasureTheory.IsDoublingMetricMeasureWith ((2 : ℝ) ^ d) Ψ := by
  refine MeasureTheory.isDoublingMetricMeasureWith_iff.mpr
    ⟨Real.one_le_rpow one_le_two hd, fun x {r} hr ↦ ⟨?_, ?_, ?_⟩⟩
  · exact hpos x (by positivity)
  · have hdoub := h x (by positivity : 0 < 2 * r) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hhalf : (1 / 2 : ℝ) * (2 * r) = r := by ring
    rwa [one_div_one_div, hhalf] at hdoub
  · exact measure_lt_top Ψ _

/-- Any finite measure `Ψ` having doubling dimension `d ≥ 0` and assigning positive measure to
every positive-radius closed ball is a globally doubling metric measure. -/
theorem toIsDoublingMetricMeasure {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {Ψ : Measure Ω} [IsFiniteMeasure Ψ] {d : ℝ} (h : HasDoublingDimension Ψ d) (hd : 0 ≤ d)
    (hpos : ∀ (x : Ω) {r : ℝ}, 0 < r → 0 < Ψ (Metric.closedBall x r)) :
    MeasureTheory.IsDoublingMetricMeasure Ψ :=
  (h.toIsDoublingMetricMeasureWith hd hpos).isDoublingMetricMeasure

/-- Any finite measure `Ψ` having doubling dimension `d ≥ 0` and assigning measure `1` to every
unit closed ball is a globally closed-ball doubling metric measure with constant `(2 : ℝ) ^ d`. -/
theorem toIsDoublingMetricMeasureWith_of_closedBall_one {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] {Ψ : Measure Ω} [IsFiniteMeasure Ψ] {d : ℝ}
    (h : HasDoublingDimension Ψ d) (hd : 0 ≤ d)
    (h1 : ∀ x : Ω, Ψ (Metric.closedBall x 1) = 1) :
    MeasureTheory.IsDoublingMetricMeasureWith ((2 : ℝ) ^ d) Ψ :=
  h.toIsDoublingMetricMeasureWith hd (h.measure_closedBall_pos h1)

/-- Any finite measure `Ψ` having doubling dimension `d ≥ 0` and assigning measure `1` to every
unit closed ball is a globally doubling metric measure. -/
theorem toIsDoublingMetricMeasure_of_closedBall_one {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] {Ψ : Measure Ω} [IsFiniteMeasure Ψ] {d : ℝ}
    (h : HasDoublingDimension Ψ d) (hd : 0 ≤ d)
    (h1 : ∀ x : Ω, Ψ (Metric.closedBall x 1) = 1) :
    MeasureTheory.IsDoublingMetricMeasure Ψ :=
  (h.toIsDoublingMetricMeasureWith_of_closedBall_one hd h1).isDoublingMetricMeasure

/-- On a second-countable pseudometric space with measurable open sets, if a probability measure
`Ψ` has doubling dimension `d`, assigns measure `1` to every closed ball of radius `1`, and has
two distinct points in `Measure.support Ψ`, then `1 ≤ d`. -/
theorem one_le_of_support_nontrivial {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] {Ψ : Measure Ω}
    [IsProbabilityMeasure Ψ] {d : ℝ} (h : HasDoublingDimension Ψ d)
    (h1 : ∀ x : Ω, Ψ (Metric.closedBall x 1) = 1)
    (hsupp : ∃ x y : Ω, x ∈ Measure.support Ψ ∧ y ∈ Measure.support Ψ ∧ 0 < dist x y) :
    1 ≤ d := by
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hsupp
  have hd_nonneg : 0 ≤ d := h.nonneg_of_measure_closedBall_one ⟨x₀, h1 x₀⟩
  let S : Set Ω := Measure.support Ψ
  have hS_meas : MeasurableSet S := (Measure.isClosed_support (μ := Ψ)).measurableSet
  have hS_prob : Ψ S = 1 := by
    have hcompl : Ψ Sᶜ = 0 := Measure.measure_compl_support (μ := Ψ)
    rw [measure_compl hS_meas (measure_ne_top Ψ S), measure_univ, tsub_eq_zero_iff_le] at hcompl
    exact (hcompl.antisymm prob_le_one).symm
  have hdist_le_one : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 1 := by
    intro u hu v hv
    by_contra huv
    push Not at huv
    set δ : ℝ := (dist u v - 1) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hdisj : Disjoint (Metric.closedBall u 1) (Metric.closedBall v δ) := by
      rw [Set.disjoint_left]
      intro w hwu hwv
      rw [Metric.mem_closedBall] at hwu hwv
      rw [dist_comm w u] at hwu
      have htri : dist u v ≤ dist u w + dist w v := dist_triangle u w v
      dsimp only [δ] at hwv
      linarith
    have hv_ball_pos : 0 < Ψ (Metric.ball v δ) := by
      by_contra hzero
      rw [not_lt, nonpos_iff_eq_zero] at hzero
      have hsmall : ∀ᶠ t in (𝓝 v).smallSets, Ψ t = 0 :=
        Filter.eventually_smallSets.mpr
          ⟨Metric.ball v δ, Metric.ball_mem_nhds v hδ_pos, fun t ht ↦ measure_mono_null ht hzero⟩
      exact (Measure.notMem_support_iff.mpr hsmall) hv
    have hv_pos : 0 < Ψ (Metric.closedBall v δ) :=
      hv_ball_pos.trans_le (measure_mono Metric.ball_subset_closedBall)
    have hunion : Ψ (Metric.closedBall u 1 ∪ Metric.closedBall v δ) =
        1 + Ψ (Metric.closedBall v δ) := by
      rw [measure_union hdisj Metric.isClosed_closedBall.measurableSet, h1 u]
    have hle1 : 1 + Ψ (Metric.closedBall v δ) ≤ 1 := hunion ▸ prob_le_one
    have hgt1 : (1 : ℝ≥0∞) < 1 + Ψ (Metric.closedBall v δ) :=
      ENNReal.lt_add_right ENNReal.one_ne_top hv_pos.ne'
    exact hgt1.not_ge hle1
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_iff.mpr ⟨1, fun u hu v hv ↦ hdist_le_one u hu v hv⟩
  set D : ℝ := Metric.diam S
  have hD_pos : 0 < D := hxy₀.trans_le (Metric.dist_le_diam_of_mem hS_bdd hx₀ hy₀)
  have hclosed_D : ∀ u ∈ S, Ψ (Metric.closedBall u D) = 1 := fun u hu ↦ by
    have hsub : S ⊆ Metric.closedBall u D := fun w hw ↦
      Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hS_bdd hw hu)
    exact ((hS_prob ▸ measure_mono hsub).antisymm prob_le_one).symm
  by_contra hd_not
  have hd_lt : d < 1 := not_le.mp hd_not
  have h2d_lt : (2 : ℝ) ^ d < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hd_lt
  have htend : Tendsto (fun η : ℝ ↦ (2 / (1 - η)) ^ d) (𝓝 0) (𝓝 ((2 : ℝ) ^ d)) := by
    have hsub : Tendsto (fun η : ℝ ↦ (1 : ℝ) - η) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    have hdiv : Tendsto (fun η : ℝ ↦ (2 : ℝ) / (1 - η)) (𝓝 0) (𝓝 2) := by
      have hd := (tendsto_const_nhds (x := (2 : ℝ))).div hsub one_ne_zero
      simpa only [Pi.div_def, div_one] using hd
    exact Filter.Tendsto.rpow hdiv (tendsto_const_nhds (x := d)) (Or.inl two_ne_zero)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.mem_nhds_iff.mp (htend.eventually (gt_mem_nhds h2d_lt))
  set η : ℝ := min (δ₁ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ₁_pos) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_sub_pos : 0 < 1 - η := by linarith
  have hM_lt : (2 / (1 - η)) ^ d < 2 := by
    have hdist_η : dist η 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
    exact hδ₁ (Metric.mem_ball.mpr hdist_η)
  have hex_uv : ∃ u ∈ S, ∃ v ∈ S, (1 - η) * D < dist u v := by
    by_contra hno
    push Not at hno
    have hdiam_le : D ≤ (1 - η) * D :=
      Metric.diam_le_of_forall_dist_le (mul_nonneg hη_sub_pos.le hD_pos.le) hno
    nlinarith
  obtain ⟨u, hu, v, hv, huv_gt⟩ := hex_uv
  set L : ℝ := dist u v
  have hL_pos : 0 < L := lt_trans (mul_pos hη_sub_pos hD_pos) huv_gt
  have hL_le_D : L ≤ D := Metric.dist_le_diam_of_mem hS_bdd hu hv
  have hdisj : Disjoint (Metric.ball u (L / 2)) (Metric.ball v (L / 2)) := by
    rw [Set.disjoint_left]
    intro w hwu hwv
    rw [Metric.mem_ball] at hwu hwv
    rw [dist_comm w u] at hwu
    have htri : L ≤ dist u w + dist w v := dist_triangle u w v
    linarith
  have hsum_le : Ψ (Metric.ball u (L / 2)) + Ψ (Metric.ball v (L / 2)) ≤ 1 := by
    rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
    exact prob_le_one
  have hhalf_le : Ψ (Metric.ball u (L / 2)) ≤ 1 / 2 ∨ Ψ (Metric.ball v (L / 2)) ≤ 1 / 2 := by
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    have hlt1 : (1 : ℝ≥0∞) < Ψ (Metric.ball u (L / 2)) + Ψ (Metric.ball v (L / 2)) := by
      have hhalf_sum : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
      rw [← hhalf_sum]
      exact ENNReal.add_lt_add hnot.1 hnot.2
    exact hlt1.not_ge hsum_le
  have hstep : ∀ w ∈ S, Ψ (Metric.ball w (L / 2)) ≤ 1 / 2 → False := fun w hw hw_le ↦ by
    have hw_closed : Ψ (Metric.closedBall w (L / 2)) ≤ 1 / 2 := by
      rwa [← h.measure_ball_eq_closedBall hd_nonneg w (half_pos hL_pos)]
    have hε_pos : 0 < L / (2 * D) := by positivity
    have hε_le : L / (2 * D) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hdoub : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal (((2 * D) / L) ^ d) * Ψ (Metric.closedBall w (L / 2)) := by
      have hrad : (L / (2 * D)) * D = L / 2 := by field_simp
      have hinv : 1 / (L / (2 * D)) = (2 * D) / L := by rw [one_div_div]
      simpa [hclosed_D w hw, hrad, hinv] using h w hD_pos hε_pos hε_le
    have hratio_le : (2 * D) / L ≤ 2 / (1 - η) := by
      rw [div_le_div_iff₀ hL_pos hη_sub_pos]
      nlinarith
    have hrpow_le : ((2 * D) / L) ^ d ≤ (2 / (1 - η)) ^ d :=
      Real.rpow_le_rpow (by positivity) hratio_le hd_nonneg
    set M : ℝ := (2 / (1 - η)) ^ d
    have hM_nonneg : 0 ≤ M := by positivity
    have hhalf_enn : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (M * (1 / 2)) := by
      calc (1 : ℝ≥0∞)
        _ ≤ ENNReal.ofReal (((2 * D) / L) ^ d) * Ψ (Metric.closedBall w (L / 2)) := hdoub
        _ ≤ ENNReal.ofReal M * (1 / 2 : ℝ≥0∞) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hrpow_le) hw_closed
        _ = ENNReal.ofReal (M * (1 / 2)) := by
            rw [hhalf_enn, ← ENNReal.ofReal_mul hM_nonneg]
    have hlt_one : ENNReal.ofReal (M * (1 / 2)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    exact hlt_one.not_ge h1_le
  rcases hhalf_le with hu_le | hv_le
  · exact hstep u hu hu_le
  · exact hstep v hv hv_le

/-- On a pseudometric space with measurable open sets, if a probability measure `Ψ` has doubling
dimension `d`, assigns measure `1` to every closed ball of radius `1`, and admits two points at
positive distance whose positive-radius closed balls all have positive `Ψ`-measure, then
`1 ≤ d`. -/
theorem one_le_of_exists_dist_pos {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ}
    (h : HasDoublingDimension Ψ d) (h1 : ∀ x : Ω, Ψ (Metric.closedBall x 1) = 1)
    (hxy : ∃ x y : Ω, 0 < dist x y ∧
      ∀ δ > 0, 0 < Ψ (Metric.closedBall x δ) ∧ 0 < Ψ (Metric.closedBall y δ)) :
    1 ≤ d := by
  obtain ⟨x, y, hdist, hpos⟩ := hxy
  have hd_nonneg : 0 ≤ d := h.nonneg_of_measure_closedBall_one ⟨x, h1 x⟩
  have hdoub : MeasureTheory.IsDoublingMetricMeasure Ψ :=
    h.toIsDoublingMetricMeasure_of_closedBall_one hd_nonneg h1
  have hsc : SecondCountableTopology Ω :=
    @MeasureTheory.IsDoublingMetricMeasure.toSecondCountableTopology Ω _ _ _ Ψ hdoub
  have hmem_supp : ∀ z : Ω, (∀ δ > 0, 0 < Ψ (Metric.closedBall z δ)) →
      z ∈ Measure.support Ψ := fun z hz ↦ by
    by_contra hz_not
    obtain ⟨U, hU_nhds, hU_sub⟩ :=
      Filter.eventually_smallSets.mp (Measure.notMem_support_iff.mp hz_not)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hball_pos : 0 < Ψ (Metric.ball z δ) := by
      rw [h.measure_ball_eq_closedBall hd_nonneg z hδ]
      exact hz δ hδ
    have hzero : Ψ (Metric.ball z δ) = 0 := hU_sub _ hball
    exact hball_pos.ne' hzero
  exact @one_le_of_support_nontrivial Ω _ _ _ hsc Ψ _ d h h1
    ⟨x, y, hmem_supp x fun δ hδ ↦ (hpos δ hδ).1,
      hmem_supp y fun δ hδ ↦ (hpos δ hδ).2, hdist⟩

end HasDoublingDimension

end Papers.arxiv_2203_00155

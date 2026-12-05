module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.RegimeCertificates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vertical-Tangency Regimes Across the Critical Parameter Bands

This module formalizes the vertical-tangency multiplicity bands of Subsection 4.1.1
(, lines 333–342) of Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator:
jump manifold and border set* (`arXiv:2203.05017v1`,
`Duffing1-2-3-v6b.tex`).

We certify both existence and exact root-count completeness at the benchmark parameters
`(γ, ζ, F) = (0.0783, 0.025, 0.1)`:
* `F₀ ∈ (0, 0.092074]` (`benchmark_exact_two_jumps_low_band`): exactly two physical jump points
  (both in the lower lobe);
* `F₀ ∈ [0.092077, 0.73850]` (`benchmark_exact_four_jumps_mid_band`, containing `[0.0921, 0.7385]`):
  exactly four physical jump points (two lower-lobe, two upper-lobe);
* `F₀ ∈ [0.73852, 6.53208]` (`benchmark_exact_two_jumps_high_band`, containing `[0.7386, 6.5320]`):
  exactly two physical jump points (both in the upper lobe).
Together with `BorderPoints` (`F₀^(2) ∈ (0.092074, 0.092077)`, `F₀^(3) ∈ (0.73849, 0.73852)`,
`F₀^(4) ∈ (6.53208, 6.53210)`) and `NoJumpRegime` (`F₀ ≥ 6.5321`), this classifies all regimes of
Subsection 4.1.1. We also certify `erratum_four_jumps_band_counterexample` at `F₀ = 0.09205` inside
the paper's truncated interval `(0.0920, 0.7385)`.

## Main declarations

* `Papers.arxiv_2203_05017.benchmark_two_jumps_low_band`:
  at least two lower-lobe physical jump points for all `F₀ ∈ (0, 7385 / 10000]`.
* `Papers.arxiv_2203_05017.benchmark_four_jumps_mid_band`:
  at least four strictly ordered physical jump points for all `F₀ ∈ [921 / 10000, 7385 / 10000]`.
* `Papers.arxiv_2203_05017.benchmark_two_jumps_high_band`:
  at least two upper-lobe physical jump points for all `F₀ ∈ [7386 / 10000, 6532 / 1000]`.
* `Papers.arxiv_2203_05017.benchmark_exact_two_jumps_low_band`:
  exact two-jump completeness across `F₀ ∈ (0, 92074 / 1000000]`.
* `Papers.arxiv_2203_05017.benchmark_exact_four_jumps_mid_band`:
  exact four-jump completeness across `F₀ ∈ [92077 / 1000000, 73850 / 100000]`.
* `Papers.arxiv_2203_05017.benchmark_exact_two_jumps_high_band`:
  exact two-jump completeness across `F₀ ∈ [73852 / 100000, 653208 / 100000]`.
* `Papers.arxiv_2203_05017.erratum_four_jumps_band_counterexample`:
  refutation of four jump points at `F₀ = 9205 / 100000 ∈ (0.0920, 0.7385)`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.1.1,
  , lines 333–341):
  `Papers.arxiv_2203_05017.benchmark_two_jumps_low_band`,
  `Papers.arxiv_2203_05017.benchmark_four_jumps_mid_band`,
  `Papers.arxiv_2203_05017.benchmark_two_jumps_high_band`,
  `Papers.arxiv_2203_05017.benchmark_exact_two_jumps_low_band`,
  `Papers.arxiv_2203_05017.benchmark_exact_four_jumps_mid_band`,
  `Papers.arxiv_2203_05017.benchmark_exact_two_jumps_high_band`.

## Formalization Notes

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.1.1,
  lines 334–339): `Papers.arxiv_2203_05017.erratum_four_jumps_band_counterexample` (`0.09205` lies
  in the truncated interval `(0.0920, 0.7385)` yet admits only two jump points because
  `F₀^(2) ≈ 0.092075`).
-/

public section

namespace Papers.arxiv_2203_05017

/-! ### 1. Degree-7 Enclosure Helpers and Two-Root Intermediate-Value Lemma -/

private def eval7 (c7 c6 c5 c4 c3 c2 c1 c0 x : ℝ) : ℝ :=
  c7 * x ^ 7 + c6 * x ^ 6 + c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0

private lemma eval7_shift (c7 c6 c5 c4 c3 c2 c1 c0 c t : ℝ) :
    eval7 c7 c6 c5 c4 c3 c2 c1 c0 (c + t) =
      eval7 c7 (7 * c7 * c + c6) (21 * c7 * c ^ 2 + 6 * c6 * c + c5)
        (35 * c7 * c ^ 3 + 15 * c6 * c ^ 2 + 5 * c5 * c + c4)
        (35 * c7 * c ^ 4 + 20 * c6 * c ^ 3 + 10 * c5 * c ^ 2 + 4 * c4 * c + c3)
        (21 * c7 * c ^ 5 + 15 * c6 * c ^ 4 + 10 * c5 * c ^ 3 + 6 * c4 * c ^ 2 + 3 * c3 * c + c2)
        (7 * c7 * c ^ 6 + 6 * c6 * c ^ 5 + 5 * c5 * c ^ 4 + 4 * c4 * c ^ 3 + 3 * c3 * c ^ 2 +
          2 * c2 * c + c1) (eval7 c7 c6 c5 c4 c3 c2 c1 c0 c) t := by
  simp only [eval7]; ring

private lemma eval7_pos_Icc {c7 c6 c5 c4 c3 c2 c1 c0 lo hi : ℝ}
    (hb : let c := (lo + hi) / 2; let δ := (hi - lo) / 2
      |7 * c7 * c ^ 6 + 6 * c6 * c ^ 5 + 5 * c5 * c ^ 4 + 4 * c4 * c ^ 3 + 3 * c3 * c ^ 2 +
          2 * c2 * c + c1| * δ +
        |21 * c7 * c ^ 5 + 15 * c6 * c ^ 4 + 10 * c5 * c ^ 3 + 6 * c4 * c ^ 2 +
          3 * c3 * c + c2| * δ ^ 2 +
        |35 * c7 * c ^ 4 + 20 * c6 * c ^ 3 + 10 * c5 * c ^ 2 + 4 * c4 * c + c3| * δ ^ 3 +
        |35 * c7 * c ^ 3 + 15 * c6 * c ^ 2 + 5 * c5 * c + c4| * δ ^ 4 +
        |21 * c7 * c ^ 2 + 6 * c6 * c + c5| * δ ^ 5 + |7 * c7 * c + c6| * δ ^ 6 + |c7| * δ ^ 7 <
        eval7 c7 c6 c5 c4 c3 c2 c1 c0 c) :
    ∀ y ∈ Set.Icc lo hi, 0 < eval7 c7 c6 c5 c4 c3 c2 c1 c0 y := by
  intro y hy; set c := (lo + hi) / 2; set δ := (hi - lo) / 2; set t := y - c
  have ht : |t| ≤ δ := abs_le.mpr
    ⟨by dsimp [t, c, δ]; linarith [hy.1], by dsimp [t, c, δ]; linarith [hy.2]⟩
  have hp : ∀ k : ℕ, ∀ b : ℝ, -(|b| * δ ^ k) ≤ b * t ^ k := fun k b ↦ by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht k) (abs_nonneg b)
    rw [← abs_pow, ← abs_mul] at h1; linarith [neg_abs_le (b * t ^ k)]
  rw [show y = c + t by simp [t], eval7_shift]; simp only [eval7] at hb ⊢
  have h1 := hp 1 (7*c7*c^6 + 6*c6*c^5 + 5*c5*c^4 + 4*c4*c^3 + 3*c3*c^2 + 2*c2*c + c1)
  simp only [pow_one] at h1
  linarith [hb, h1,
    hp 2 (21*c7*c^5 + 15*c6*c^4 + 10*c5*c^3 + 6*c4*c^2 + 3*c3*c + c2),
    hp 3 (35*c7*c^4 + 20*c6*c^3 + 10*c5*c^2 + 4*c4*c + c3),
    hp 4 (35*c7*c^3 + 15*c6*c^2 + 5*c5*c + c4),
    hp 5 (21*c7*c^2 + 6*c6*c + c5), hp 6 (7*c7*c + c6), hp 7 c7]

private lemma eval7_pos_le {c7 c6 c5 c4 c3 c2 c1 c0 b : ℝ}
    (hs : 0 < eval7 c7 c6 c5 c4 c3 c2 c1 c0 b ∧
      7 * c7 * b ^ 6 + 6 * c6 * b ^ 5 + 5 * c5 * b ^ 4 + 4 * c4 * b ^ 3 +
        3 * c3 * b ^ 2 + 2 * c2 * b + c1 ≤ 0 ∧
      0 ≤ 21 * c7 * b ^ 5 + 15 * c6 * b ^ 4 + 10 * c5 * b ^ 3 + 6 * c4 * b ^ 2 +
        3 * c3 * b + c2 ∧
      35 * c7 * b ^ 4 + 20 * c6 * b ^ 3 + 10 * c5 * b ^ 2 + 4 * c4 * b + c3 ≤ 0 ∧
      0 ≤ 35 * c7 * b ^ 3 + 15 * c6 * b ^ 2 + 5 * c5 * b + c4 ∧
      21 * c7 * b ^ 2 + 6 * c6 * b + c5 ≤ 0 ∧ 0 ≤ 7 * c7 * b + c6 ∧ c7 ≤ 0) :
    ∀ x ≤ b, 0 < eval7 c7 c6 c5 c4 c3 c2 c1 c0 x := by
  intro x hx; set h := b - x; have hh : 0 ≤ h := sub_nonneg.mpr hx
  rw [show x = b + (-h) by simp [h], eval7_shift, eval7]
  have he : ∀ (k : ℕ) (d : ℝ), 0 ≤ d → 0 ≤ d * (-h) ^ (2 * k) := fun k d hd ↦ by
    rw [pow_mul]; exact mul_nonneg hd (pow_nonneg (sq_nonneg _) k)
  have ho : ∀ (k : ℕ) (d : ℝ), d ≤ 0 → 0 ≤ d * (-h) ^ (2 * k + 1) := fun k d hd ↦ by
    rw [pow_succ, pow_mul]
    exact mul_nonneg_of_nonpos_of_nonpos hd
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg _) k) (by linarith))
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have t1 := ho 0 _ h1; have t2 := he 1 _ h2; have t3 := ho 1 _ h3; have t4 := he 2 _ h4
  have t5 := ho 2 _ h5; have t6 := he 3 _ h6; have t7 := ho 3 _ h7
  simp only [Nat.mul_zero, Nat.zero_add, pow_one, Nat.reduceMul, Nat.reduceAdd] at t1 t2 t3 t4
  simp only [Nat.reduceMul, Nat.reduceAdd] at t5 t6 t7
  linarith [h0, t1, t2, t3, t4, t5, t6, t7]

private lemma exists_two_benchmark_roots_on_Icc {F₀ a₁ m a₂ : ℝ} (hF0 : 0 < F₀)
    (ha₁_nn : 0 ≤ a₁) (hm1 : a₁ < m) (hm2 : m < a₂)
    (h1 : 0 < jumpFn a₁ benchmarkGamma benchmarkZeta benchmarkF F₀)
    (hm : jumpFn m benchmarkGamma benchmarkZeta benchmarkF F₀ < 0)
    (h2 : 0 < jumpFn a₂ benchmarkGamma benchmarkZeta benchmarkF F₀) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      a₁ ≤ A₀₁ ∧ A₀₁ < m ∧ m < A₀₂ ∧ A₀₂ ≤ a₂ ∧
        IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  have hcont : Continuous fun a ↦ jumpFn a benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    simp_rw [jumpFn_eq_factored]; fun_prop
  obtain ⟨A₀₁, hm₁, hJ₁⟩ := intermediate_value_Icc' hm1.le hcont.continuousOn ⟨hm.le, h1.le⟩
  obtain ⟨A₀₂, hm₂, hJ₂⟩ := intermediate_value_Icc hm2.le hcont.continuousOn ⟨hm.le, h2.le⟩
  have hA₀₁ : 0 < A₀₁ := by
    rcases ha₁_nn.eq_or_lt with rfl | hpos
    · exact lt_of_le_of_ne hm₁.1 fun h0 ↦ by rw [← h0] at hJ₁; linarith
    · exact lt_of_lt_of_le hpos hm₁.1
  obtain ⟨Ω₁, hΩ₁, A₁₁, hA₁₁, hp₁⟩ :=
    (exists_physicalJumpPoint_of_benchmark_pos_root hF0).mpr ⟨hA₀₁, hJ₁⟩
  obtain ⟨Ω₂, hΩ₂, A₁₂, hA₁₂, hp₂⟩ :=
    (exists_physicalJumpPoint_of_benchmark_pos_root hF0).mpr ⟨by linarith [hm₂.1], hJ₂⟩
  exact ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, by linarith [hm₂.1], A₁₂, hA₁₂, hm₁.1,
    lt_of_le_of_ne hm₁.2 (fun h ↦ by rw [h] at hJ₁; linarith),
    lt_of_le_of_ne hm₂.1 (fun h ↦ by rw [← h] at hJ₂; linarith), hm₂.2, hp₁, hp₂⟩

/-! ### 2. Low, Mid, and High Vertical-Tangency Bands -/

private noncomputable def lowRay7 (k γ ζ F y : ℝ) : ℝ :=
  eval7 (-4000 * γ ^ 7 * k ^ 21 * ζ ^ 2) (16000 * γ ^ 6 * k ^ 18 * ζ ^ 2)
    (-120 * γ ^ 5 * k ^ 15 * (5 * F ^ 2 * γ * k ^ 2 + 199 * ζ ^ 2))
    (8 * γ ^ 4 * k ^ 12 * (60 * F ^ 2 * γ * k ^ 3 * ζ ^ 2 + 240 * F ^ 2 * γ * k ^ 2 + 1939 * ζ ^ 2))
    (-2 * γ ^ 3 * k ^ 9 *
      (384 * F ^ 2 * γ * k ^ 3 * ζ ^ 2 + 1083 * F ^ 2 * γ * k ^ 2 + 1624 * ζ ^ 2))
    (6 * γ ^ 2 * k ^ 6 * (-6 * F ^ 4 * γ ^ 2 * k ^ 5 + 12 * F ^ 2 * γ * k ^ 3 * ζ ^ 2 +
      163 * F ^ 2 * γ * k ^ 2 - 88 * ζ ^ 2))
    (2 * γ * k ^ 3 * (-18 * F ^ 4 * γ ^ 2 * k ^ 5 + 120 * F ^ 2 * γ * k ^ 3 * ζ ^ 2 -
      69 * F ^ 2 * γ * k ^ 2 + 76 * ζ ^ 2))
    (-9 * F ^ 4 * γ ^ 2 * k ^ 5 - 24 * F ^ 2 * γ * k ^ 3 * ζ ^ 2 +
      6 * F ^ 2 * γ * k ^ 2 - 8 * ζ ^ 2) y

/-- For every forcing bias `F₀ ∈ (0, 7385 / 10000]`, the benchmark oscillator admits at least two
distinct lower-lobe physical jump points with `0 < A₀₁ < A₀₂` and
`10 * benchmarkGamma * A₀₂ ^ 3 < F₀`. -/
theorem benchmark_two_jumps_low_band {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Ioc (0 : ℝ) (7385 / 10000)) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      A₀₁ < A₀₂ ∧ 10 * benchmarkGamma * A₀₂ ^ 3 < F₀ ∧
        IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  set m : ℝ := (65 / 54) * F₀; set a₂ := Real.signedCbrt (F₀ / (10 * benchmarkGamma))
  have ha₂_pos : 0 < a₂ := Real.signedCbrt_pos_iff.mpr (div_pos hF0.1 (by positivity))
  have ha₂_cube : 10 * benchmarkGamma * a₂ ^ 3 = F₀ := by
    rw [show a₂ = Real.signedCbrt (F₀ / (10 * benchmarkGamma)) from rfl,
      Real.signedCbrt_pow_three]; field_simp [hγ.ne']
  have hm_lt : m < a₂ := by
    rw [← Real.signedCbrt_cube m, show a₂ = Real.signedCbrt (F₀ / (10 * benchmarkGamma)) from rfl,
      Real.signedCbrt_lt_signedCbrt_iff, lt_div_iff₀ (by positivity)]
    have hsq : F₀ ^ 2 ≤ (7385 / 10000 : ℝ) ^ 2 := by nlinarith [hF0.1, hF0.2]
    have hpow : 10 * benchmarkGamma * (65 / 54 : ℝ) ^ 3 * F₀ ^ 2 < 1 := by
      rw [benchmarkGamma_def]; nlinarith
    have hm3 : 10 * benchmarkGamma * m ^ 3 =
        F₀ * (10 * benchmarkGamma * (65 / 54 : ℝ) ^ 3 * F₀ ^ 2) := by simp only [m]; ring
    nlinarith [hF0.1]
  have hJ0 : 0 < jumpFn 0 benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    rw [jumpFn_eq_factored, benchmarkZeta_def]; have : 0 < F₀ ^ 7 := pow_pos hF0.1 7; nlinarith
  have hJm : jumpFn m benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by
    have hQ : 0 < lowRay7 (65 / 54) benchmarkGamma benchmarkZeta benchmarkF (F₀ ^ 2) := by
      rw [lowRay7]
      refine eval7_pos_le (b := (7385 / 10000) ^ 2) ?_ (F₀ ^ 2) (by nlinarith [hF0.1, hF0.2])
      simp only [eval7, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]; norm_num
    have hev : F₀ ^ 7 * lowRay7 (65 / 54) benchmarkGamma benchmarkZeta benchmarkF (F₀ ^ 2) =
        -jumpFn m benchmarkGamma benchmarkZeta benchmarkF F₀ := by
      simp only [lowRay7, eval7, jumpFn_eq_factored, m]; ring
    have := mul_pos (pow_pos hF0.1 7) hQ; linarith
  obtain ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
      -, hlt1, hgt2, hle2, hp₁, hp₂⟩ := exists_two_benchmark_roots_on_Icc hF0.1 le_rfl
    (mul_pos (by norm_num) hF0.1) hm_lt hJ0 hJm
    (benchmark_jumpFn_pos_of_cube_eq ha₂_pos hF0.1 (Or.inl ha₂_cube))
  have ha02_ne : A₀₂ ≠ a₂ := fun h ↦ by
    have hJ2 := ((exists_physicalJumpPoint_of_benchmark_pos_root hF0.1).mp
      ⟨Ω₂, hΩ₂, A₁₂, hA₁₂, hp₂⟩).2
    have := benchmark_jumpFn_pos_of_cube_eq ha₂_pos hF0.1 (Or.inl ha₂_cube)
    rw [h] at hJ2; linarith
  have hpow := pow_lt_pow_left₀ (lt_of_le_of_ne hle2 ha02_ne) hA₀₂.le (by norm_num : 3 ≠ 0)
  exact ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
    lt_trans hlt1 hgt2, by nlinarith, hp₁, hp₂⟩

private noncomputable def negJumpF07 (A₀ γ ζ F F₀ : ℝ) : ℝ :=
  eval7 (-8 * ζ ^ 2) (152 * γ * ζ ^ 2 * A₀ ^ 3)
    (-528 * γ ^ 2 * ζ ^ 2 * A₀ ^ 6 + 6 * F ^ 2 * γ * A₀ ^ 2)
    (-3248 * γ ^ 3 * ζ ^ 2 * A₀ ^ 9 - 138 * F ^ 2 * γ ^ 2 * A₀ ^ 5 -
      24 * F ^ 2 * γ * ζ ^ 2 * A₀ ^ 3)
    (15512 * γ ^ 4 * ζ ^ 2 * A₀ ^ 12 + 978 * F ^ 2 * γ ^ 3 * A₀ ^ 8 +
      240 * F ^ 2 * γ ^ 2 * ζ ^ 2 * A₀ ^ 6)
    (-23880 * γ ^ 5 * ζ ^ 2 * A₀ ^ 15 - 2166 * F ^ 2 * γ ^ 4 * A₀ ^ 11 +
      72 * F ^ 2 * γ ^ 3 * ζ ^ 2 * A₀ ^ 9 - 9 * F ^ 4 * γ ^ 2 * A₀ ^ 5)
    (16000 * γ ^ 6 * ζ ^ 2 * A₀ ^ 18 + 1920 * F ^ 2 * γ ^ 5 * A₀ ^ 14 -
      768 * F ^ 2 * γ ^ 4 * ζ ^ 2 * A₀ ^ 12 - 36 * F ^ 4 * γ ^ 3 * A₀ ^ 8)
    (-4000 * γ ^ 7 * ζ ^ 2 * A₀ ^ 21 - 600 * F ^ 2 * γ ^ 6 * A₀ ^ 17 +
      480 * F ^ 2 * γ ^ 5 * ζ ^ 2 * A₀ ^ 15 - 36 * F ^ 4 * γ ^ 4 * A₀ ^ 11) F₀

private lemma eval_negJumpF07 (A₀ γ ζ F F₀ : ℝ) :
    negJumpF07 A₀ γ ζ F F₀ = -jumpFn A₀ γ ζ F F₀ := by
  simp only [negJumpF07, eval7, jumpFn_eq_factored]; ring

private lemma four_jumps_mid_band_ext {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (92077 / 1000000 : ℝ) (73850 / 100000)) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      ∃ Ω₃ > 0, ∃ A₀₃ > 0, ∃ A₁₃ > 0, ∃ Ω₄ > 0, ∃ A₀₄ > 0, ∃ A₁₄ > 0,
        A₀₁ < A₀₂ ∧ A₀₂ < A₀₃ ∧ A₀₃ < A₀₄ ∧
        10 * benchmarkGamma * A₀₂ ^ 3 < F₀ ∧
        F₀ < 10 * benchmarkGamma * A₀₃ ^ 3 ∧ benchmarkGamma * A₀₄ ^ 3 < F₀ ∧
        IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₃ A₀₃ A₁₃ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₄ A₀₄ A₁₄ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF0_pos : 0 < F₀ := by linarith [hF0.1]
  obtain ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
      hlt12, hcube2, hp₁, hp₂⟩ := benchmark_two_jumps_low_band ⟨hF0_pos, by linarith [hF0.2]⟩
  have hmid : ∀ m lo hi : ℝ, (benchmarkGamma * m ^ 3 < lo ∧ hi < 10 * benchmarkGamma * m ^ 3) →
      (∀ y ∈ Set.Icc lo hi, 0 < negJumpF07 m benchmarkGamma benchmarkZeta benchmarkF y) →
      F₀ ∈ Set.Icc lo hi → ∃ m : ℝ, Real.signedCbrt (F₀ / (10 * benchmarkGamma)) < m ∧
        m < Real.signedCbrt (F₀ / benchmarkGamma) ∧
        jumpFn m benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by
    intro m lo hi hcub hy hI
    have h1 : F₀ / (10 * benchmarkGamma) < m ^ 3 := by
      have := hcub.2; have := hI.2; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h2 : m ^ 3 < F₀ / benchmarkGamma := by
      have := hcub.1; have := hI.1; rw [lt_div_iff₀ hγ]; nlinarith
    have hp := hy F₀ hI; rw [eval_negJumpF07] at hp
    refine ⟨m, ?_, ?_, by linarith⟩ <;>
      (rwa [← Real.signedCbrt_cube m, Real.signedCbrt_lt_signedCbrt_iff])
  obtain ⟨m, hm1, hm2, hJm⟩ : ∃ m : ℝ, Real.signedCbrt (F₀ / (10 * benchmarkGamma)) < m ∧
      m < Real.signedCbrt (F₀ / benchmarkGamma) ∧
      jumpFn m benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by
    refine
      (if h0 : F₀ ≤ 921 / 10000 then
        hmid (7048 / 10000) (92077 / 1000000) (921 / 10000) ?_ ?_ ⟨hF0.1, h0⟩
      else if h1 : F₀ ≤ 47 / 500 then
        hmid (705 / 1000) (921 / 10000) (47 / 500) ?_ ?_ ⟨(not_le.mp h0).le, h1⟩
      else if h2 : F₀ ≤ 1 / 10 then
        hmid (705 / 1000) (47 / 500) (1 / 10) ?_ ?_ ⟨(not_le.mp h1).le, h2⟩
      else if h3 : F₀ ≤ 3 / 20 then
        hmid (705 / 1000) (1 / 10) (3 / 20) ?_ ?_ ⟨(not_le.mp h2).le, h3⟩
      else if h4 : F₀ ≤ 1 / 5 then
        hmid (9 / 10) (3 / 20) (1 / 5) ?_ ?_ ⟨(not_le.mp h3).le, h4⟩
      else if h5 : F₀ ≤ 2 / 5 then
        hmid (9 / 10) (1 / 5) (2 / 5) ?_ ?_ ⟨(not_le.mp h4).le, h5⟩
      else hmid (12 / 10) (2 / 5) (73850 / 100000) ?_ ?_ ⟨(not_le.mp h5).le, hF0.2⟩) <;>
      first
      | (rw [benchmarkGamma_def]; norm_num; done)
      | (intro y hy; rw [negJumpF07]; refine eval7_pos_Icc ?_ y hy; dsimp only
         rw [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]; simp only [eval7]; norm_num)
  set a₁ := Real.signedCbrt (F₀ / (10 * benchmarkGamma))
  set a₂ := Real.signedCbrt (F₀ / benchmarkGamma)
  have ha₁_pos : 0 < a₁ := Real.signedCbrt_pos_iff.mpr (div_pos hF0_pos (by positivity))
  have ha₂_pos : 0 < a₂ := Real.signedCbrt_pos_iff.mpr (div_pos hF0_pos hγ)
  have ha₁_cube : 10 * benchmarkGamma * a₁ ^ 3 = F₀ := by
    rw [show a₁ = Real.signedCbrt (F₀ / (10 * benchmarkGamma)) from rfl,
      Real.signedCbrt_pow_three]; field_simp [hγ.ne']
  have ha₂_cube : benchmarkGamma * a₂ ^ 3 = F₀ := by
    rw [show a₂ = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    field_simp [hγ.ne']
  obtain ⟨Ω₃, hΩ₃, A₀₃, hA₀₃, A₁₃, hA₁₃, Ω₄, hΩ₄, A₀₄, hA₀₄, A₁₄, hA₁₄,
      hle_a1, hlt3, hgt4, hle_a2, hp₃, hp₄⟩ :=
    exists_two_benchmark_roots_on_Icc hF0_pos ha₁_pos.le hm1 hm2
      (benchmark_jumpFn_pos_of_cube_eq ha₁_pos hF0_pos (Or.inl ha₁_cube)) hJm
      (benchmark_jumpFn_pos_of_cube_eq ha₂_pos hF0_pos (Or.inr ha₂_cube))
  have hlt_a1 : A₀₂ < a₁ := by
    rw [← Real.signedCbrt_cube A₀₂, show a₁ = Real.signedCbrt (F₀ / (10 * benchmarkGamma)) from rfl,
      Real.signedCbrt_lt_signedCbrt_iff, lt_div_iff₀ (by positivity), mul_comm]; exact hcube2
  have hJ3 : jumpFn A₀₃ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((exists_physicalJumpPoint_of_benchmark_pos_root hF0_pos).mp ⟨Ω₃, hΩ₃, A₁₃, hA₁₃, hp₃⟩).2
  have ha03_ne : A₀₃ ≠ a₁ := fun h ↦ by
    have := benchmark_jumpFn_pos_of_cube_eq ha₁_pos hF0_pos (Or.inl ha₁_cube)
    rw [← h] at this; linarith
  have ha1_lt3 : a₁ < A₀₃ := lt_of_le_of_ne hle_a1 ha03_ne.symm
  have hpow3 := pow_lt_pow_left₀ ha1_lt3 ha₁_pos.le (by norm_num : 3 ≠ 0)
  have hcube3 : F₀ < 10 * benchmarkGamma * A₀₃ ^ 3 := by nlinarith
  have hJ4 : jumpFn A₀₄ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((exists_physicalJumpPoint_of_benchmark_pos_root hF0_pos).mp ⟨Ω₄, hΩ₄, A₁₄, hA₁₄, hp₄⟩).2
  have ha04_ne : A₀₄ ≠ a₂ := fun h ↦ by
    have := benchmark_jumpFn_pos_of_cube_eq ha₂_pos hF0_pos (Or.inr ha₂_cube)
    rw [← h] at this; linarith
  have hlt4_a2 : A₀₄ < a₂ := lt_of_le_of_ne hle_a2 ha04_ne
  have hpow4 := pow_lt_pow_left₀ hlt4_a2 hA₀₄.le (by norm_num : 3 ≠ 0)
  have hcube4 : benchmarkGamma * A₀₄ ^ 3 < F₀ := by nlinarith
  exact ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, Ω₃, hΩ₃, A₀₃, hA₀₃,
    A₁₃, hA₁₃, Ω₄, hΩ₄, A₀₄, hA₀₄, A₁₄, hA₁₄, hlt12, lt_of_lt_of_le hlt_a1 hle_a1,
    lt_trans hlt3 hgt4, hcube2, hcube3, hcube4, hp₁, hp₂, hp₃, hp₄⟩

/-- For every forcing bias `F₀ ∈ [921 / 10000, 7385 / 10000]`, the benchmark oscillator admits at
least four strictly ordered physical jump points (`two` in the lower lobe and `two` in the upper
lobe). -/
theorem benchmark_four_jumps_mid_band {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (921 / 10000 : ℝ) (7385 / 10000)) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      ∃ Ω₃ > 0, ∃ A₀₃ > 0, ∃ A₁₃ > 0, ∃ Ω₄ > 0, ∃ A₀₄ > 0, ∃ A₁₄ > 0,
        A₀₁ < A₀₂ ∧ A₀₂ < A₀₃ ∧ A₀₃ < A₀₄ ∧
          IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
          IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
          IsPhysicalJumpPoint Ω₃ A₀₃ A₁₃ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
          IsPhysicalJumpPoint Ω₄ A₀₄ A₁₄ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  obtain ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, Ω₃, hΩ₃, A₀₃, hA₀₃,
      A₁₃, hA₁₃, Ω₄, hΩ₄, A₀₄, hA₀₄, A₁₄, hA₁₄, h12, h23, h34, -, -, -, hp₁, hp₂, hp₃, hp₄⟩ :=
    four_jumps_mid_band_ext (F₀ := F₀) ⟨by linarith [hF0.1], by linarith [hF0.2]⟩
  exact ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, Ω₃, hΩ₃, A₀₃, hA₀₃,
    A₁₃, hA₁₃, Ω₄, hΩ₄, A₀₄, hA₀₄, A₁₄, hA₁₄, h12, h23, h34, hp₁, hp₂, hp₃, hp₄⟩

private noncomputable def high7 (c γ ζ F y : ℝ) : ℝ :=
  eval7 0 0 (-8 * γ ^ 7 * ζ ^ 2 * (c ^ 3 - 1) ^ 4 * (10 * c ^ 3 - 1) ^ 2 * (5 * c ^ 3 + 1)) 0
    (-6 * F ^ 2 * γ ^ 6 * c ^ 2 * (c ^ 3 - 1) ^ 3 * (10 * c ^ 3 - 1) ^ 2)
    (24 * F ^ 2 * γ ^ 5 * ζ ^ 2 * c ^ 3 * (c ^ 3 - 1) ^ 2 * (10 * c ^ 3 - 1) * (2 * c ^ 3 + 1))
    0 (-9 * F ^ 4 * γ ^ 4 * c ^ 5 * (2 * c ^ 3 + 1) ^ 2) y

private lemma two_jumps_high_band_ext {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (73852 / 100000 : ℝ) (653208 / 100000)) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      A₀₁ < A₀₂ ∧ F₀ < 10 * benchmarkGamma * A₀₁ ^ 3 ∧ benchmarkGamma * A₀₂ ^ 3 < F₀ ∧
        IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF0_pos : 0 < F₀ := by linarith [hF0.1]
  set s := Real.signedCbrt (F₀ / benchmarkGamma)
  have hs_pos : 0 < s := Real.signedCbrt_pos_iff.mpr (div_pos hF0_pos hγ)
  have hs_cube : benchmarkGamma * s ^ 3 = F₀ := by
    rw [show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    field_simp [hγ.ne']
  have hr_mem : s ^ 2 ∈ Set.Icc (223 / 50 : ℝ) (1909237 / 100000) := by
    have hs6 : (s ^ 2) ^ 3 = (F₀ / benchmarkGamma) ^ 2 := by
      rw [show (s ^ 2) ^ 3 = (s ^ 3) ^ 2 by ring,
        show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    have hpow : (223 / 50 : ℝ) ^ 3 < (s ^ 2) ^ 3 ∧ (s ^ 2) ^ 3 < (1909237 / 100000 : ℝ) ^ 3 := by
      rw [hs6, benchmarkGamma_def]; constructor <;> nlinarith [hF0.1, hF0.2]
    constructor <;> by_contra! h <;>
      [exact absurd hpow.1 (not_lt_of_ge (pow_le_pow_left₀ (by positivity) h.le 3));
       exact absurd hpow.2 (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) h.le 3))]
  have hhigh : ∀ c lo hi : ℝ, s ^ 2 ∈ Set.Icc lo hi → (1 / 10 : ℝ) < c ^ 3 → c ^ 3 < 1 →
      (∀ y ∈ Set.Icc lo hi, 0 < high7 c benchmarkGamma benchmarkZeta benchmarkF y) →
      ∃ m : ℝ, Real.signedCbrt (F₀ / (10 * benchmarkGamma)) < m ∧ m < s ∧
        jumpFn m benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by
    intro c lo hi hmem hc1 hc2 hp_all
    have hp := hp_all (s ^ 2) hmem
    have hev : s ^ 11 * high7 c benchmarkGamma benchmarkZeta benchmarkF (s ^ 2) =
        -jumpFn (c * s) benchmarkGamma benchmarkZeta benchmarkF F₀ := by
      dsimp only [high7, eval7]; rw [← hs_cube, jumpFn_eq_factored]; ring
    have hs11 : 0 < s ^ 11 := pow_pos hs_pos 11
    have hJm : jumpFn (c * s) benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by nlinarith
    have hc_pos : 0 < c := by
      by_contra! hle; have := Odd.pow_nonpos (by decide : Odd 3) hle; linarith
    have hc_lt : c < 1 := by by_contra! hge; have := one_le_pow₀ (n := 3) hge; linarith
    have hm1 : Real.signedCbrt (F₀ / (10 * benchmarkGamma)) < c * s := by
      rw [← Real.signedCbrt_cube (c * s), Real.signedCbrt_lt_signedCbrt_iff,
        div_lt_iff₀ (by positivity), ← hs_cube]
      nlinarith [pow_pos hs_pos 3, show 10 * benchmarkGamma * (c * s) ^ 3 -
        benchmarkGamma * s ^ 3 = benchmarkGamma * s ^ 3 * (10 * c ^ 3 - 1) by ring]
    exact ⟨c * s, hm1, by nlinarith, hJm⟩
  obtain ⟨m, hm1, hm2, hJm⟩ : ∃ m : ℝ, Real.signedCbrt (F₀ / (10 * benchmarkGamma)) < m ∧
      m < s ∧ jumpFn m benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by
    refine
      (if h1 : s ^ 2 ≤ 713 / 100 then hhigh (9 / 10) (223 / 50) (713 / 100) ⟨hr_mem.1, h1⟩ ?_ ?_ ?_
      else if h2 : s ^ 2 ≤ 49 / 5 then
        hhigh (9 / 10) (713 / 100) (49 / 5) ⟨(not_le.mp h1).le, h2⟩ ?_ ?_ ?_
      else if h3 : s ^ 2 ≤ 131 / 10 then
        hhigh (97 / 100) (49 / 5) (131 / 10) ⟨(not_le.mp h2).le, h3⟩ ?_ ?_ ?_
      else if h4 : s ^ 2 ≤ 82 / 5 then
        hhigh (97 / 100) (131 / 10) (82 / 5) ⟨(not_le.mp h3).le, h4⟩ ?_ ?_ ?_
      else if h5 : s ^ 2 ≤ 190922 / 10000 then
        hhigh (4909 / 5000) (82 / 5) (190922 / 10000) ⟨(not_le.mp h4).le, h5⟩ ?_ ?_ ?_
      else hhigh (98183 / 100000) (190922 / 10000) (1909237 / 100000)
        ⟨(not_le.mp h5).le, hr_mem.2⟩ ?_ ?_ ?_)
    all_goals
      first
      | (norm_num; done)
      | (intro y hy; rw [high7]; refine eval7_pos_Icc ?_ y hy; dsimp only
         rw [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]; simp only [eval7]; norm_num)
  set a₁ := Real.signedCbrt (F₀ / (10 * benchmarkGamma))
  have ha₁_pos : 0 < a₁ := Real.signedCbrt_pos_iff.mpr (div_pos hF0_pos (by positivity))
  have ha₁_cube : 10 * benchmarkGamma * a₁ ^ 3 = F₀ := by
    rw [show a₁ = Real.signedCbrt (F₀ / (10 * benchmarkGamma)) from rfl,
      Real.signedCbrt_pow_three]; field_simp [hγ.ne']
  obtain ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
      hle1, hlt1, hgt2, hle2, hp₁, hp₂⟩ := exists_two_benchmark_roots_on_Icc hF0_pos ha₁_pos.le
    hm1 hm2 (benchmark_jumpFn_pos_of_cube_eq ha₁_pos hF0_pos (Or.inl ha₁_cube)) hJm
    (benchmark_jumpFn_pos_of_cube_eq hs_pos hF0_pos (Or.inr hs_cube))
  have hJ1 : jumpFn A₀₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((exists_physicalJumpPoint_of_benchmark_pos_root hF0_pos).mp ⟨Ω₁, hΩ₁, A₁₁, hA₁₁, hp₁⟩).2
  have ha01_ne : A₀₁ ≠ a₁ := fun h ↦ by
    have := benchmark_jumpFn_pos_of_cube_eq ha₁_pos hF0_pos (Or.inl ha₁_cube)
    rw [← h] at this; linarith
  have hpow1 := pow_lt_pow_left₀ (lt_of_le_of_ne hle1 ha01_ne.symm) ha₁_pos.le (by norm_num : 3 ≠ 0)
  have hcube1 : F₀ < 10 * benchmarkGamma * A₀₁ ^ 3 := by nlinarith
  have hJ2 : jumpFn A₀₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((exists_physicalJumpPoint_of_benchmark_pos_root hF0_pos).mp ⟨Ω₂, hΩ₂, A₁₂, hA₁₂, hp₂⟩).2
  have ha02_ne : A₀₂ ≠ s := fun h ↦ by
    have := benchmark_jumpFn_pos_of_cube_eq hs_pos hF0_pos (Or.inr hs_cube)
    rw [← h] at this; linarith
  have hpow2 := pow_lt_pow_left₀ (lt_of_le_of_ne hle2 ha02_ne) hA₀₂.le (by norm_num : 3 ≠ 0)
  have hcube2 : benchmarkGamma * A₀₂ ^ 3 < F₀ := by nlinarith
  exact ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
    lt_trans hlt1 hgt2, hcube1, hcube2, hp₁, hp₂⟩

/-- For every forcing bias `F₀ ∈ [7386 / 10000, 6532 / 1000]`, the benchmark oscillator admits at
least two distinct upper-lobe physical jump points `0 < A₀₁ < A₀₂`. -/
theorem benchmark_two_jumps_high_band {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (7386 / 10000 : ℝ) (6532 / 1000)) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      A₀₁ < A₀₂ ∧
        IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  obtain ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, h12, -, -, hp₁, hp₂⟩ :=
    two_jumps_high_band_ext (F₀ := F₀) ⟨by linarith [hF0.1], by linarith [hF0.2]⟩
  exact ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, h12, hp₁, hp₂⟩

/-! ### 3. Exact Multiplicity Completeness Across All Three Positive Regimes -/

private lemma eq_or_eq_lower_lobe {F₀ a₁ a₂ a : ℝ}
    (hF0 : F₀ ∈ Set.Ioc (0 : ℝ) (73850 / 100000))
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂ : 10 * benchmarkGamma * a₂ ^ 3 < F₀)
    (hz₁ : jumpFn a₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₂ : jumpFn a₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (ha : 0 < a) (hacub : 10 * benchmarkGamma * a ^ 3 < F₀)
    (hza : jumpFn a benchmarkGamma benchmarkZeta benchmarkF F₀ = 0) :
    a = a₁ ∨ a = a₂ := by
  rcases lt_trichotomy a a₁ with hlt1 | rfl | hgt1
  · exact False.elim (lowerLobe_at_most_two_jumps hF0 ha ha₂ ⟨hlt1, ha₁₂⟩ hza hz₁ hz₂)
  · exact Or.inl rfl
  · rcases lt_trichotomy a a₂ with hlt2 | rfl | hgt2
    · exact False.elim (lowerLobe_at_most_two_jumps hF0 ha₁ ha₂ ⟨hgt1, hlt2⟩ hz₁ hza hz₂)
    · exact Or.inr rfl
    · exact False.elim (lowerLobe_at_most_two_jumps hF0 ha₁ hacub ⟨ha₁₂, hgt2⟩ hz₁ hz₂ hza)

private lemma eq_or_eq_upper_lobe {F₀ a₁ a₂ a : ℝ}
    (hF0 : F₀ ∈ Set.Icc (92074 / 1000000 : ℝ) (653210 / 100000))
    (ha₁ : F₀ < 10 * benchmarkGamma * a₁ ^ 3) (ha₁₂ : a₁ < a₂)
    (ha₂ : benchmarkGamma * a₂ ^ 3 < F₀)
    (hz₁ : jumpFn a₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₂ : jumpFn a₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (ha : F₀ < 10 * benchmarkGamma * a ^ 3) (hacub : benchmarkGamma * a ^ 3 < F₀)
    (hza : jumpFn a benchmarkGamma benchmarkZeta benchmarkF F₀ = 0) :
    a = a₁ ∨ a = a₂ := by
  rcases lt_trichotomy a a₁ with hlt1 | rfl | hgt1
  · exact False.elim (upperLobe_at_most_two_jumps hF0 ha ha₂ ⟨hlt1, ha₁₂⟩ hza hz₁ hz₂)
  · exact Or.inl rfl
  · rcases lt_trichotomy a a₂ with hlt2 | rfl | hgt2
    · exact False.elim (upperLobe_at_most_two_jumps hF0 ha₁ ha₂ ⟨hgt1, hlt2⟩ hz₁ hza hz₂)
    · exact Or.inr rfl
    · exact False.elim (upperLobe_at_most_two_jumps hF0 ha₁ hacub ⟨ha₁₂, hgt2⟩ hz₁ hz₂ hza)

private lemma benchmark_jump_match_abs {F₀ Ω Ω' A₀ A₁' : ℝ}
    (hF0 : 0 < F₀) (hΩ' : 0 < Ω')
    (hj : IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀)
    (hp' : IsPhysicalJumpPoint Ω' A₀ A₁' benchmarkGamma benchmarkZeta benchmarkF F₀) :
    |Ω| = Ω' := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hs1 := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.ne').mp hj).2.2
  have hs2 := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.ne').mp hp'.isJumpPoint).2.2
  have hsq : |Ω| ^ 2 = Ω' ^ 2 := by rw [sq_abs, hs1, ← hs2]
  exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp hsq).trans (abs_of_pos hΩ') |>
    fun h ↦ by rwa [abs_abs] at h

private lemma benchmark_jump_match_phys {F₀ Ω Ω' A₀ A₁ A₁' : ℝ}
    (hF0 : 0 < F₀) (hΩ : 0 < Ω) (hΩ' : 0 < Ω') (hA₁ : 0 < A₁) (hA₁' : 0 < A₁')
    (hp : IsPhysicalJumpPoint Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF F₀)
    (hp' : IsPhysicalJumpPoint Ω' A₀ A₁' benchmarkGamma benchmarkZeta benchmarkF F₀) :
    Ω = Ω' ∧ A₁ = A₁' := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hω_eq : Ω = Ω' := by
    simpa [abs_of_pos hΩ] using benchmark_jump_match_abs hF0 hΩ' hp.isJumpPoint hp'
  have hA0_pos :=
    pos_of_steadyFn_eq_zero hγ hF hF0 ((isJumpPoint_iff ..).mp hp.isJumpPoint).1
  have h1e1 := ((implicitSteadyState_iff ..).mp ((isPhysicalJumpPoint_iff ..).mp hp).1).2
  have h1e2 := ((implicitSteadyState_iff ..).mp ((isPhysicalJumpPoint_iff ..).mp hp').1).2
  rw [eq1e_def] at h1e1 h1e2
  have hsq : A₁ ^ 2 = A₁' ^ 2 := by
    have : (3 / 2) * benchmarkGamma * A₀ * (A₁ ^ 2 - A₁' ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
  exact ⟨hω_eq, by rwa [sq_eq_sq_iff_abs_eq_abs, abs_of_pos hA₁, abs_of_pos hA₁'] at hsq⟩

/-- Exact two-jump completeness on the low forcing-bias band `F₀ ∈ (0, 92074 / 1000000]`:
there exist exactly two lower-lobe physical jump points (`A₀₁ < A₀₂` with `10 γ A₀₂³ < F₀`),
every real `IsJumpPoint` has `(|Ω|, A₀) = (Ωᵢ, A₀ᵢ)` for `i ∈ {1, 2}`, and every positive
`IsPhysicalJumpPoint` coincides with `(Ω₁, A₀₁, A₁₁)` or `(Ω₂, A₀₂, A₁₂)`. -/
theorem benchmark_exact_two_jumps_low_band {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Ioc (0 : ℝ) (92074 / 1000000)) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      A₀₁ < A₀₂ ∧ 10 * benchmarkGamma * A₀₂ ^ 3 < F₀ ∧
      IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
      IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
      (∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ →
        (|Ω| = Ω₁ ∧ A₀ = A₀₁) ∨ (|Ω| = Ω₂ ∧ A₀ = A₀₂)) ∧
      (∀ Ω > 0, ∀ A₀ : ℝ, ∀ A₁ > 0,
        IsPhysicalJumpPoint Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF F₀ →
          (Ω = Ω₁ ∧ A₀ = A₀₁ ∧ A₁ = A₁₁) ∨ (Ω = Ω₂ ∧ A₀ = A₀₂ ∧ A₁ = A₁₂)) := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  obtain ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
      hlt12, hcube2, hp₁, hp₂⟩ :=
    benchmark_two_jumps_low_band ⟨hF0.1, by linarith [hF0.2]⟩
  have hJ1 : jumpFn A₀₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.1.ne').mp hp₁.isJumpPoint).1
  have hJ2 : jumpFn A₀₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.1.ne').mp hp₂.isJumpPoint).1
  have hall_jump : ∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ →
      (|Ω| = Ω₁ ∧ A₀ = A₀₁) ∨ (|Ω| = Ω₂ ∧ A₀ = A₀₂) := by
    intro Ω A₀ hj
    obtain ⟨hA0_pos, hcub⟩ :=
      pos_and_cube_lt_of_steadyFn_eq_zero hγ hF hF0.1 ((isJumpPoint_iff ..).mp hj).1
    have hJ := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.1.ne').mp hj).1
    have hlo : 10 * benchmarkGamma * A₀ ^ 3 < F₀ := by
      by_contra! hge
      have hpos := lowBand_upperLobe_no_jump hF0 hge hcub.le
      linarith
    rcases eq_or_eq_lower_lobe ⟨hF0.1, by linarith [hF0.2]⟩ hA₀₁ hlt12 hcube2 hJ1 hJ2
      hA0_pos hlo hJ with rfl | rfl
    · exact Or.inl ⟨benchmark_jump_match_abs hF0.1 hΩ₁ hj hp₁, rfl⟩
    · exact Or.inr ⟨benchmark_jump_match_abs hF0.1 hΩ₂ hj hp₂, rfl⟩
  refine ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
    hlt12, hcube2, hp₁, hp₂, hall_jump, ?_⟩
  intro Ω hΩ A₀ A₁ hA₁ hp
  rcases hall_jump Ω A₀ hp.isJumpPoint with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨rfl, rfl⟩ := benchmark_jump_match_phys hF0.1 hΩ hΩ₁ hA₁ hA₁₁ hp hp₁
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := benchmark_jump_match_phys hF0.1 hΩ hΩ₂ hA₁ hA₁₂ hp hp₂
    exact Or.inr ⟨rfl, rfl, rfl⟩

/-- Exact four-jump completeness on the middle forcing-bias band
`F₀ ∈ [92077 / 1000000, 73850 / 100000]` (containing `[0.0921, 0.7385]`): there exist exactly
four strictly ordered physical jump points (`two` lower-lobe and `two` upper-lobe), every real
`IsJumpPoint` has `(|Ω|, A₀) = (Ωᵢ, A₀ᵢ)`, and every positive `IsPhysicalJumpPoint` coincides with
one of the four triples `(Ωᵢ, A₀ᵢ, A₁ᵢ)`. -/
theorem benchmark_exact_four_jumps_mid_band {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (92077 / 1000000 : ℝ) (73850 / 100000)) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      ∃ Ω₃ > 0, ∃ A₀₃ > 0, ∃ A₁₃ > 0, ∃ Ω₄ > 0, ∃ A₀₄ > 0, ∃ A₁₄ > 0,
        A₀₁ < A₀₂ ∧ A₀₂ < A₀₃ ∧ A₀₃ < A₀₄ ∧
        IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₃ A₀₃ A₁₃ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω₄ A₀₄ A₁₄ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        (∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ →
          (|Ω| = Ω₁ ∧ A₀ = A₀₁) ∨ (|Ω| = Ω₂ ∧ A₀ = A₀₂) ∨
          (|Ω| = Ω₃ ∧ A₀ = A₀₃) ∨ (|Ω| = Ω₄ ∧ A₀ = A₀₄)) ∧
        (∀ Ω > 0, ∀ A₀ : ℝ, ∀ A₁ > 0,
          IsPhysicalJumpPoint Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF F₀ →
            (Ω = Ω₁ ∧ A₀ = A₀₁ ∧ A₁ = A₁₁) ∨ (Ω = Ω₂ ∧ A₀ = A₀₂ ∧ A₁ = A₁₂) ∨
            (Ω = Ω₃ ∧ A₀ = A₀₃ ∧ A₁ = A₁₃) ∨ (Ω = Ω₄ ∧ A₀ = A₀₄ ∧ A₁ = A₁₄)) := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hF0_pos : 0 < F₀ := by linarith [hF0.1]
  obtain ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, Ω₃, hΩ₃, A₀₃, hA₀₃,
      A₁₃, hA₁₃, Ω₄, hΩ₄, A₀₄, hA₀₄, A₁₄, hA₁₄, h12, h23, h34, hcube2, hcube3, hcube4,
      hp₁, hp₂, hp₃, hp₄⟩ := four_jumps_mid_band_ext hF0
  have hJ1 : jumpFn A₀₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hp₁.isJumpPoint).1
  have hJ2 : jumpFn A₀₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hp₂.isJumpPoint).1
  have hJ3 : jumpFn A₀₃ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hp₃.isJumpPoint).1
  have hJ4 : jumpFn A₀₄ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hp₄.isJumpPoint).1
  have hall_jump : ∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ →
      (|Ω| = Ω₁ ∧ A₀ = A₀₁) ∨ (|Ω| = Ω₂ ∧ A₀ = A₀₂) ∨
      (|Ω| = Ω₃ ∧ A₀ = A₀₃) ∨ (|Ω| = Ω₄ ∧ A₀ = A₀₄) := by
    intro Ω A₀ hj
    obtain ⟨hA0_pos, hcub⟩ :=
      pos_and_cube_lt_of_steadyFn_eq_zero hγ hF hF0_pos ((isJumpPoint_iff ..).mp hj).1
    have hJ := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hj).1
    rcases lt_trichotomy (10 * benchmarkGamma * A₀ ^ 3) F₀ with hlo | heq | hhi
    · rcases eq_or_eq_lower_lobe ⟨hF0_pos, hF0.2⟩ hA₀₁ h12 hcube2 hJ1 hJ2
        hA0_pos hlo hJ with rfl | rfl
      · exact Or.inl ⟨benchmark_jump_match_abs hF0_pos hΩ₁ hj hp₁, rfl⟩
      · exact Or.inr (Or.inl ⟨benchmark_jump_match_abs hF0_pos hΩ₂ hj hp₂, rfl⟩)
    · have hpos := benchmark_jumpFn_pos_of_cube_eq hA0_pos hF0_pos (Or.inl heq)
      linarith
    · rcases eq_or_eq_upper_lobe ⟨by linarith [hF0.1], by linarith [hF0.2]⟩ hcube3 h34 hcube4
        hJ3 hJ4 hhi hcub hJ with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨benchmark_jump_match_abs hF0_pos hΩ₃ hj hp₃, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨benchmark_jump_match_abs hF0_pos hΩ₄ hj hp₄, rfl⟩))
  refine ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, Ω₃, hΩ₃, A₀₃, hA₀₃,
    A₁₃, hA₁₃, Ω₄, hΩ₄, A₀₄, hA₀₄, A₁₄, hA₁₄, h12, h23, h34, hp₁, hp₂, hp₃, hp₄, hall_jump, ?_⟩
  intro Ω hΩ A₀ A₁ hA₁ hp
  rcases hall_jump Ω A₀ hp.isJumpPoint with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨rfl, rfl⟩ := benchmark_jump_match_phys hF0_pos hΩ hΩ₁ hA₁ hA₁₁ hp hp₁
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := benchmark_jump_match_phys hF0_pos hΩ hΩ₂ hA₁ hA₁₂ hp hp₂
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := benchmark_jump_match_phys hF0_pos hΩ hΩ₃ hA₁ hA₁₃ hp hp₃
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · obtain ⟨rfl, rfl⟩ := benchmark_jump_match_phys hF0_pos hΩ hΩ₄ hA₁ hA₁₄ hp hp₄
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- Exact two-jump completeness on the high forcing-bias band
`F₀ ∈ [73852 / 100000, 653208 / 100000]` (containing `[0.7386, 6.5320]`): there exist exactly
two upper-lobe physical jump points (`A₀₁ < A₀₂` with `F₀ < 10 γ A₀₁³ ∧ γ A₀₂³ < F₀`), every
real `IsJumpPoint` has `(|Ω|, A₀) = (Ωᵢ, A₀ᵢ)`, and every positive `IsPhysicalJumpPoint`
coincides with `(Ω₁, A₀₁, A₁₁)` or `(Ω₂, A₀₂, A₁₂)`. -/
theorem benchmark_exact_two_jumps_high_band {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (73852 / 100000 : ℝ) (653208 / 100000)) :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      A₀₁ < A₀₂ ∧ F₀ < 10 * benchmarkGamma * A₀₁ ^ 3 ∧ benchmarkGamma * A₀₂ ^ 3 < F₀ ∧
      IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
      IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
      (∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ →
        (|Ω| = Ω₁ ∧ A₀ = A₀₁) ∨ (|Ω| = Ω₂ ∧ A₀ = A₀₂)) ∧
      (∀ Ω > 0, ∀ A₀ : ℝ, ∀ A₁ > 0,
        IsPhysicalJumpPoint Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF F₀ →
          (Ω = Ω₁ ∧ A₀ = A₀₁ ∧ A₁ = A₁₁) ∨ (Ω = Ω₂ ∧ A₀ = A₀₂ ∧ A₁ = A₁₂)) := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hF0_pos : 0 < F₀ := by linarith [hF0.1]
  obtain ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
      hlt12, hcube1, hcube2, hp₁, hp₂⟩ := two_jumps_high_band_ext hF0
  have hJ1 : jumpFn A₀₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hp₁.isJumpPoint).1
  have hJ2 : jumpFn A₀₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hp₂.isJumpPoint).1
  have hall_jump : ∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ →
      (|Ω| = Ω₁ ∧ A₀ = A₀₁) ∨ (|Ω| = Ω₂ ∧ A₀ = A₀₂) := by
    intro Ω A₀ hj
    obtain ⟨hA0_pos, hcub⟩ :=
      pos_and_cube_lt_of_steadyFn_eq_zero hγ hF hF0_pos ((isJumpPoint_iff ..).mp hj).1
    have hJ := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hj).1
    have hhi : F₀ < 10 * benchmarkGamma * A₀ ^ 3 := by
      by_contra! hle
      have hpos := highBand_lowerLobe_no_jump hF0 hA0_pos.le hle
      linarith
    rcases eq_or_eq_upper_lobe ⟨by linarith [hF0.1], by linarith [hF0.2]⟩ hcube1 hlt12 hcube2
      hJ1 hJ2 hhi hcub hJ with rfl | rfl
    · exact Or.inl ⟨benchmark_jump_match_abs hF0_pos hΩ₁ hj hp₁, rfl⟩
    · exact Or.inr ⟨benchmark_jump_match_abs hF0_pos hΩ₂ hj hp₂, rfl⟩
  refine ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂,
    hlt12, hcube1, hcube2, hp₁, hp₂, hall_jump, ?_⟩
  intro Ω hΩ A₀ A₁ hA₁ hp
  rcases hall_jump Ω A₀ hp.isJumpPoint with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨rfl, rfl⟩ := benchmark_jump_match_phys hF0_pos hΩ hΩ₁ hA₁ hA₁₁ hp hp₁
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := benchmark_jump_match_phys hF0_pos hΩ hΩ₂ hA₁ hA₁₂ hp hp₂
    exact Or.inr ⟨rfl, rfl, rfl⟩

/-- Compiling counterexample for the truncated four-jump interval `(0.0920, 0.7385)` stated in
Subsection 4.1.1 (lines 334–339): at `F₀ = 9205 / 100000 ∈ (0.0920, 0.7385)`, no four strictly
ordered jump amplitudes can exist because `9205 / 100000 < F₀^(2) ≈ 0.092075`. -/
theorem erratum_four_jumps_band_counterexample (Ω A₀ : Fin 4 → ℝ) (hmono : StrictMono A₀)
    (hjumps : ∀ i,
      IsJumpPoint (Ω i) (A₀ i) benchmarkGamma benchmarkZeta benchmarkF (9205 / 100000)) :
    False := by
  obtain ⟨_, _, a₁, _, _, _, _, _, a₂, _, _, _, _, _, _, _, hall, _⟩ :=
    benchmark_exact_two_jumps_low_band (F₀ := 9205 / 100000) ⟨by norm_num, by norm_num⟩
  have hmem : ∀ i : Fin 4, A₀ i = a₁ ∨ A₀ i = a₂ := fun i ↦ by
    rcases hall (Ω i) (A₀ i) (hjumps i) with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have h01 : A₀ 0 < A₀ 1 := hmono (by decide : (0 : Fin 4) < 1)
  have h12 : A₀ 1 < A₀ 2 := hmono (by decide : (1 : Fin 4) < 2)
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;>
    rcases hmem 2 with h2 | h2 <;> linarith

end Papers.arxiv_2203_05017

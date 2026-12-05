module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Bounds on Irrationality
   Measures and the Flint-Hills Series", arXiv:2208.13356 (v1),
   https://arxiv.org/abs/2208.13356. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2208_13356.Defs

import PaperLib.NumberTheory.DiophantineApproximation.ContinuedFractionLimit
import Mathlib.Analysis.PSeries

/-!
# Sparsity and Growth Rate of Good Rational Approximations

This module formalizes Theorem 2.5 (`\label{thm:a}`, "Good approximations are rare") from Alex
Meiburg, *Bounds on Irrationality Measures and the Flint–Hills Series* (`arXiv:2208.13356`),
established under standard Lean axioms on top of `Papers.arxiv_2208_13356.Defs`:

1. **Infinitude of good approximation denominators** (`goodApproxDens_infinite`): for any `α > 0`
   with finite irrationality measure `μ(α)` and any `ε₁ > 0`, the denominator set
   `goodApproxDens α ε₁` is infinite.
2. **Differencing bound for `ε₂`-close good approximations** (`goodApproxDens_close_diff_bound`,
   `exists_max_gap_goodApproxDens`): when `0 < ε₂ < 1` and `μ(α) > 1 + ε₁ / (1 - ε₂)`, the
   difference fraction `(p₂ - p₁) / (q₂ - q₁)` of two sufficiently large `ε₂`-close `ε₁`-good
   approximations `(p₁, q₁)` and `(p₂, q₂)` has approximation exponent strictly exceeding `μ(α)`,
   forcing `q₂ - q₁ ≤ Q_max` for a uniform constant `Q_max`.
3. **Interval density and polynomial growth** (`goodApproxDens_interval_ncard_le`,
   `goodApproxDens_nth_growth`): each interval `(q₁, q₁ + ⌊q₁ ^ ε₂⌋]` contains at most
   `Q_max + 1` elements of `goodApproxDens α ε₁`, yielding the lower bound
   `c * n ^ (1 / (1 - ε₂)) ≤ Nat.nth (· ∈ goodApproxDens α ε₁) n` for all `n ≥ 1`.
4. **Summability over subsets of good approximations**
   (`summable_rpow_neg_of_subset_goodApproxDens`): for every `T ⊆ goodApproxDens α ε₁` and
   `γ > 1 - ε₂`, the series `∑_{q ∈ T} q ^ (-γ)` converges.

## Main declarations

- `Papers.arxiv_2208_13356.goodApproxDens_infinite`
- `Papers.arxiv_2208_13356.goodApproxDens_close_diff_bound`
- `Papers.arxiv_2208_13356.exists_max_gap_goodApproxDens`
- `Papers.arxiv_2208_13356.goodApproxDens_interval_ncard_le`
- `Papers.arxiv_2208_13356.goodApproxDens_nth_growth`
- `Papers.arxiv_2208_13356.summable_rpow_neg_of_subset_goodApproxDens`
- `Papers.arxiv_2208_13356.goodApproxDens_nth_growth_goldenRatio`

## Source correspondence

- `main.tex`:
  - Theorem 2.5 (`\label{thm:a}`, lines 96–100 and proof on lines 201–261):
    `goodApproxDens_infinite`, `goodApproxDens_close_diff_bound`,
    `exists_max_gap_goodApproxDens`, `goodApproxDens_interval_ncard_le`,
    `goodApproxDens_nth_growth`.
-/

public section

namespace Papers.arxiv_2208_13356

open Filter Set
open scoped ENNReal

/-! ### Infinitude of good approximation denominators -/

private theorem goodApproxDens_mono_eps {α ε₁' ε₁ : ℝ} (hε : ε₁' ≤ ε₁) :
    goodApproxDens α ε₁' ⊆ goodApproxDens α ε₁ := by
  intro q hq
  obtain ⟨hfin, hq0, p, hp0, habs_pos, habs_lt⟩ := mem_goodApproxDens_iff.mp hq
  refine mem_goodApproxDens_iff.mpr ⟨hfin, hq0, p, hp0, habs_pos, lt_of_lt_of_le habs_lt ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)

/-- For any positive real `α` with finite irrationality measure and any `ε₁ > 0`, the set
`goodApproxDens α ε₁` of denominators of `ε₁`-good rational approximations to `α` is infinite. -/
theorem goodApproxDens_infinite {α ε₁ : ℝ} (hα : 0 < α) (hε₁ : 0 < ε₁)
    (hfin : irrationalityMeasure α ≠ ⊤) :
    (goodApproxDens α ε₁).Infinite := by
  set μ : ℝ := (irrationalityMeasure α).toReal
  have hμ_ge_one : 1 ≤ μ := by
    have h1 : (1 : ℝ≥0∞) ≤ irrationalityMeasure α := by
      rw [irrationalityMeasure_def]
      exact TauCeti.one_le_irrationalityExponent α
    exact ENNReal.toReal_mono hfin h1
  set ε₁' : ℝ := min ε₁ (1 / 2)
  have hε₁'_pos : 0 < ε₁' := lt_min hε₁ (by norm_num)
  have hε₁'_le : ε₁' ≤ 1 / 2 := min_le_right _ _
  set s' : ℝ := μ - ε₁'
  have hs'_pos : 0 < s' := by linarith
  have hs'_lt : ENNReal.ofReal s' < irrationalityMeasure α := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs'_pos.le).mpr (by linarith)
  have hS_inf : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-s')}.Infinite :=
    infinite_rat_of_lt_irrationalityMeasure hs'_lt
  have hS_ball : ∀ r ∈ {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-s')},
      (r : ℝ) ∈ Metric.ball α 1 := by
    intro r hr
    rw [mem_ofPred_eq] at hr
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    have hd1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
    have hrpow1 : (r.den : ℝ) ^ (-s') ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
    exact hr.trans_le hrpow1
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / α) ^ (1 / s'))
  have hfin_den : {r : ℚ | r.den ≤ N ∧ (r : ℝ) ∈ Metric.ball α 1}.Finite :=
    (Metric.isBounded_ball (x := α) (r := 1)).finite_setOf_rat_den_le N
  have hfin_eq : {r : ℚ | (r : ℝ) = α}.Finite :=
    Set.Subsingleton.finite fun r₁ hr₁ r₂ hr₂ ↦ Rat.cast_injective (hr₁.trans hr₂.symm)
  set S' : Set ℚ :=
    {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-s')} \
      ({r : ℚ | r.den ≤ N ∧ (r : ℝ) ∈ Metric.ball α 1} ∪ {r : ℚ | (r : ℝ) = α})
  have hS'_inf : S'.Infinite := hS_inf.sdiff (hfin_den.union hfin_eq)
  have hS'_maps : Set.MapsTo Rat.den S' (goodApproxDens α ε₁') := by
    intro r hr
    rcases hr with ⟨hrS, hrNot⟩
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or] at hrNot
    have hr_ball : (r : ℝ) ∈ Metric.ball α 1 := hS_ball r hrS
    have hN_lt : N < r.den := Nat.lt_of_not_ge fun hle ↦ hrNot.1 ⟨hle, hr_ball⟩
    have hr_ne : (r : ℝ) ≠ α := hrNot.2
    rw [mem_ofPred_eq] at hrS
    have hrpow_lt_α : (r.den : ℝ) ^ (-s') < α := by
      have h1 : (1 / α) ^ (1 / s') < (r.den : ℝ) := hN.trans (by exact_mod_cast hN_lt)
      have h2 : ((1 / α) ^ (1 / s')) ^ s' < (r.den : ℝ) ^ s' :=
        Real.rpow_lt_rpow (by positivity) h1 hs'_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs'_pos.ne', Real.rpow_one] at h2
      rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_comm₀ (by positivity) hα, ← one_div]
      exact h2
    have habs_lt_α : |α - (r : ℝ)| < α := hrS.trans hrpow_lt_α
    have hr_pos : 0 < r := by
      rw [← Rat.cast_pos (K := ℝ)]
      linarith [(abs_sub_lt_iff.mp habs_lt_α).1]
    exact mem_goodApproxDens_of_rat hfin hr_pos hr_ne hrS
  have hS'_fibers : ∀ q : ℕ, (S' ∩ Rat.den ⁻¹' {q}).Finite := by
    intro q
    refine ((Metric.isBounded_ball (x := α) (r := 1)).finite_setOf_rat_den_le q).subset ?_
    rintro r ⟨⟨hrS, _⟩, hq⟩
    rw [mem_preimage, mem_singleton_iff] at hq
    exact ⟨hq.le, hS_ball r hrS⟩
  have himg_inf : (Rat.den '' S').Infinite := by
    intro himg_fin
    apply hS'_inf
    have hsub : S' ⊆ ⋃ q ∈ Rat.den '' S', S' ∩ Rat.den ⁻¹' {q} := by
      intro r hr
      exact mem_iUnion₂.mpr ⟨r.den, mem_image_of_mem _ hr, hr, rfl⟩
    exact (himg_fin.biUnion fun q _ ↦ hS'_fibers q).subset hsub
  exact (himg_inf.mono hS'_maps.image_subset).mono (goodApproxDens_mono_eps (min_le_left _ _))

/-! ### Differencing bound for `ε₂`-close good approximations -/

private theorem exists_q0_slack {α ε₁ ε₂ : ℝ} (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hμ : 1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal) :
    ∃ (q₀ : ℕ) (η : ℝ), 2 ≤ q₀ ∧ 0 < η ∧ 0 < Real.logb 2 (q₀ : ℝ) ∧
      ((irrationalityMeasure α).toReal - ε₁ - 1) / ε₂ =
        (irrationalityMeasure α).toReal - 1 + η + 1 / (ε₂ * Real.logb 2 (q₀ : ℝ)) := by
  set μ : ℝ := (irrationalityMeasure α).toReal
  have h1m : 0 < 1 - ε₂ := sub_pos.mpr hε₂1
  set gap : ℝ := μ - (1 + ε₁ / (1 - ε₂))
  have hgap : 0 < gap := sub_pos.mpr hμ
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / ((1 - ε₂) * gap)))
  set q₀ : ℕ := max 2 n₀
  have hq₀_ge2 : 2 ≤ q₀ := le_max_left _ _
  have hq₀_gt1 : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 1 < q₀)
  have hlog2_pos : 0 < Real.logb 2 (q₀ : ℝ) :=
    Real.logb_pos (by norm_num) hq₀_gt1
  have hlog2_gt : 1 / ((1 - ε₂) * gap) < Real.logb 2 (q₀ : ℝ) := by
    have hq₀_gt : (2 : ℝ) ^ (1 / ((1 - ε₂) * gap)) < (q₀ : ℝ) :=
      hn₀.trans_le (by exact_mod_cast le_max_right 2 n₀)
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hq₀_gt
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlt
  have hterm_lt : 1 / ((1 - ε₂) * Real.logb 2 (q₀ : ℝ)) < gap := by
    rw [div_lt_iff₀ (mul_pos h1m hlog2_pos)]
    have h1 := (div_lt_iff₀ (mul_pos h1m hgap)).mp hlog2_gt
    linarith
  set L : ℝ := gap - 1 / ((1 - ε₂) * Real.logb 2 (q₀ : ℝ))
  have hL : 0 < L := sub_pos.mpr hterm_lt
  refine ⟨q₀, L * (1 - ε₂) / ε₂, hq₀_ge2, div_pos (mul_pos hL h1m) hε₂0, hlog2_pos, ?_⟩
  have hε₂_ne : ε₂ ≠ 0 := hε₂0.ne'
  have h1m_ne : 1 - ε₂ ≠ 0 := h1m.ne'
  have hlog_ne : Real.logb 2 (q₀ : ℝ) ≠ 0 := hlog2_pos.ne'
  dsimp only [L, gap, μ]
  field_simp
  ring

private theorem diff_approx_rpow_lt {ε₁ ε₂ μ η : ℝ} {q₀ q₁ q₂ : ℕ}
    (hε₁ : 0 < ε₁) (hε₂0 : 0 < ε₂) (hη : 0 < η) (hμ_sub : 0 < μ - ε₁ - 1)
    (hq₀1 : q₀ < q₁) (hq12 : q₁ < q₂)
    (hclose : (q₂ : ℝ) - (q₁ : ℝ) < (q₁ : ℝ) ^ ε₂)
    (htwo : (2 : ℝ) ≤ (q₁ : ℝ) ^ (1 / Real.logb 2 (q₀ : ℝ)))
    (hid : (μ - ε₁ - 1) / ε₂ = μ - 1 + η + 1 / (ε₂ * Real.logb 2 (q₀ : ℝ))) :
    2 * (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) / ((q₂ - q₁ : ℕ) : ℝ) <
      ((q₂ - q₁ : ℕ) : ℝ) ^ (-(μ + η)) := by
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
  have hd_pos : (0 : ℝ) < ((q₂ - q₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q₂ - q₁)
  have hd_eq : ((q₂ - q₁ : ℕ) : ℝ) = (q₂ : ℝ) - (q₁ : ℝ) := Nat.cast_sub hq12.le
  set E : ℝ := μ - ε₁ - 1 - 1 / Real.logb 2 (q₀ : ℝ)
  have hE_eq : E = ε₂ * (μ - 1 + η) := by
    have h1 := congrArg (fun t ↦ ε₂ * t) hid
    have hε₂_ne : ε₂ ≠ 0 := hε₂0.ne'
    dsimp only [E]
    field_simp at h1 ⊢
    linarith
  have hμ1_pos : 0 < μ - 1 + η := by linarith
  have hE_pos : 0 < E := by rw [hE_eq]; exact mul_pos hε₂0 hμ1_pos
  have hstep1 : 2 * (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) ≤ (q₁ : ℝ) ^ (-E) := by
    calc 2 * (q₁ : ℝ) ^ (-(μ - ε₁ - 1))
        ≤ (q₁ : ℝ) ^ (1 / Real.logb 2 (q₀ : ℝ)) * (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) :=
          mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hq₁_pos.le _)
      _ = (q₁ : ℝ) ^ (1 / Real.logb 2 (q₀ : ℝ) + -(μ - ε₁ - 1)) :=
          (Real.rpow_add hq₁_pos _ _).symm
      _ = (q₁ : ℝ) ^ (-E) := by
          congr 1
          dsimp only [E]
          ring
  have hd_rpow_lt : ((q₂ - q₁ : ℕ) : ℝ) ^ (1 / ε₂) < (q₁ : ℝ) := by
    have hlt : ((q₂ - q₁ : ℕ) : ℝ) < (q₁ : ℝ) ^ ε₂ := by rwa [hd_eq]
    have h1 := Real.rpow_lt_rpow hd_pos.le hlt (one_div_pos.mpr hε₂0)
    rwa [← Real.rpow_mul hq₁_pos.le, mul_one_div_cancel hε₂0.ne', Real.rpow_one] at h1
  have hstep2 : (q₁ : ℝ) ^ (-E) < ((q₂ - q₁ : ℕ) : ℝ) ^ (-(μ - 1 + η)) := by
    have h1 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hd_pos _) hd_rpow_lt
      (neg_lt_zero.mpr hE_pos)
    rw [← Real.rpow_mul hd_pos.le] at h1
    have hexp : 1 / ε₂ * -E = -(μ - 1 + η) := by
      rw [hE_eq]
      field_simp [hε₂0.ne']
    rwa [hexp] at h1
  calc 2 * (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) / ((q₂ - q₁ : ℕ) : ℝ)
      ≤ (q₁ : ℝ) ^ (-E) / ((q₂ - q₁ : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hstep1 hd_pos.le
    _ < ((q₂ - q₁ : ℕ) : ℝ) ^ (-(μ - 1 + η)) / ((q₂ - q₁ : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hstep2 hd_pos
    _ = ((q₂ - q₁ : ℕ) : ℝ) ^ (-(μ - 1 + η)) / ((q₂ - q₁ : ℕ) : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
    _ = ((q₂ - q₁ : ℕ) : ℝ) ^ (-(μ - 1 + η) - 1) :=
        (Real.rpow_sub hd_pos _ _).symm
    _ = ((q₂ - q₁ : ℕ) : ℝ) ^ (-(μ + η)) := by
        congr 1
        ring

/-- For any two sufficiently large `ε₂`-close `ε₁`-good approximations `(p₁, q₁)` and `(p₂, q₂)` to
`α` (when `0 < ε₂ < 1`, `irrationalityMeasure α ≠ ⊤`, and `μ(α) > 1 + ε₁ / (1 - ε₂)`), their
difference `(p₂ - p₁) / (q₂ - q₁)` approximates `α` with exponent strictly greater than `μ(α)`. -/
theorem goodApproxDens_close_diff_bound {α ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1) (hfin : irrationalityMeasure α ≠ ⊤)
    (hμ : 1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal) :
    ∃ (q₀ : ℕ) (η : ℝ), 2 ≤ q₀ ∧ 0 < η ∧
      ∀ {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}, q₀ < q₁ → q₁ < q₂ →
        (q₂ : ℝ) - (q₁ : ℝ) < (q₁ : ℝ) ^ ε₂ →
        |α - (p₁ : ℝ) / (q₁ : ℝ)| < (q₁ : ℝ) ^ (-((irrationalityMeasure α).toReal - ε₁)) →
        |α - (p₂ : ℝ) / (q₂ : ℝ)| < (q₂ : ℝ) ^ (-((irrationalityMeasure α).toReal - ε₁)) →
        |((p₂ - p₁ : ℤ) : ℝ) / ((q₂ - q₁ : ℕ) : ℝ) - α| <
          ((q₂ - q₁ : ℕ) : ℝ) ^ (-((irrationalityMeasure α).toReal + η)) := by
  obtain ⟨q₀, η, hq₀_ge2, hη, hlog2_pos, hid⟩ := exists_q0_slack hε₂0 hε₂1 hμ
  refine ⟨q₀, η, hq₀_ge2, hη, ?_⟩
  intro p₁ p₂ q₁ q₂ hq₀1 hq12 hclose_lt hp₁_lt hp₂_lt
  set μ : ℝ := (irrationalityMeasure α).toReal
  have h1m : 0 < 1 - ε₂ := sub_pos.mpr hε₂1
  have hμ_ge_one : 1 ≤ μ := by
    dsimp only [μ]
    rw [irrationalityMeasure_def] at hfin ⊢
    exact ENNReal.toReal_mono hfin (TauCeti.one_le_irrationalityExponent α)
  have hμ_sub : 0 < μ - ε₁ - 1 := by
    have : 0 < μ - (1 + ε₁ / (1 - ε₂)) := sub_pos.mpr hμ
    have : 0 < ε₁ * ε₂ / (1 - ε₂) := div_pos (mul_pos hε₁ hε₂0) h1m
    have heq : μ - ε₁ - 1 = (μ - (1 + ε₁ / (1 - ε₂))) + ε₁ * ε₂ / (1 - ε₂) := by
      field_simp [h1m.ne']
      ring
    linarith
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
  have hd_pos : (0 : ℝ) < ((q₂ - q₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q₂ - q₁)
  have hd_eq : ((q₂ - q₁ : ℕ) : ℝ) = (q₂ : ℝ) - (q₁ : ℝ) := Nat.cast_sub hq12.le
  set A : ℝ := (p₁ : ℝ) / (q₁ : ℝ) - α
  set B : ℝ := (p₂ : ℝ) / (q₂ : ℝ) - α
  have hq₁A : |(q₁ : ℝ) * A| < (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) := by
    rw [abs_mul, abs_of_pos hq₁_pos]
    have hA : |A| < (q₁ : ℝ) ^ (-(μ - ε₁)) := by
      simpa [A, abs_sub_comm] using hp₁_lt
    calc (q₁ : ℝ) * |A|
        < (q₁ : ℝ) * (q₁ : ℝ) ^ (-(μ - ε₁)) := mul_lt_mul_of_pos_left hA hq₁_pos
      _ = (q₁ : ℝ) ^ (1 : ℝ) * (q₁ : ℝ) ^ (-(μ - ε₁)) := by rw [Real.rpow_one]
      _ = (q₁ : ℝ) ^ (1 + -(μ - ε₁)) := (Real.rpow_add hq₁_pos _ _).symm
      _ = (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) := by congr 1; ring
  have hq₂B : |(q₂ : ℝ) * B| < (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) := by
    rw [abs_mul, abs_of_pos hq₂_pos]
    have hB : |B| < (q₂ : ℝ) ^ (-(μ - ε₁)) := by
      simpa [B, abs_sub_comm] using hp₂_lt
    have hq₂_bound : (q₂ : ℝ) * |B| < (q₂ : ℝ) ^ (-(μ - ε₁ - 1)) := by
      calc (q₂ : ℝ) * |B|
          < (q₂ : ℝ) * (q₂ : ℝ) ^ (-(μ - ε₁)) := mul_lt_mul_of_pos_left hB hq₂_pos
        _ = (q₂ : ℝ) ^ (1 : ℝ) * (q₂ : ℝ) ^ (-(μ - ε₁)) := by rw [Real.rpow_one]
        _ = (q₂ : ℝ) ^ (1 + -(μ - ε₁)) := (Real.rpow_add hq₂_pos _ _).symm
        _ = (q₂ : ℝ) ^ (-(μ - ε₁ - 1)) := by congr 1; ring
    have hmono : (q₂ : ℝ) ^ (-(μ - ε₁ - 1)) ≤ (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) :=
      Real.rpow_le_rpow_of_nonpos hq₁_pos (by exact_mod_cast hq12.le) (by linarith)
    exact hq₂_bound.trans_le hmono
  have hdiff_id : ((p₂ - p₁ : ℤ) : ℝ) / ((q₂ - q₁ : ℕ) : ℝ) - α =
      ((q₂ : ℝ) * B - (q₁ : ℝ) * A) / ((q₂ - q₁ : ℕ) : ℝ) := by
    rw [hd_eq]
    dsimp only [A, B]
    push_cast
    have hq1_ne : (q₁ : ℝ) ≠ 0 := hq₁_pos.ne'
    have hq2_ne : (q₂ : ℝ) ≠ 0 := hq₂_pos.ne'
    have hd_ne : (q₂ : ℝ) - (q₁ : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hdiff_le : |((p₂ - p₁ : ℤ) : ℝ) / ((q₂ - q₁ : ℕ) : ℝ) - α| <
      2 * (q₁ : ℝ) ^ (-(μ - ε₁ - 1)) / ((q₂ - q₁ : ℕ) : ℝ) := by
    rw [hdiff_id, abs_div, abs_of_pos hd_pos]
    refine div_lt_div_of_pos_right ?_ hd_pos
    have htri : |(q₂ : ℝ) * B - (q₁ : ℝ) * A| ≤ |(q₂ : ℝ) * B| + |(q₁ : ℝ) * A| :=
      abs_sub _ _
    linarith
  have htwo : (2 : ℝ) ≤ (q₁ : ℝ) ^ (1 / Real.logb 2 (q₀ : ℝ)) := by
    have h2eq : (2 : ℝ) = (q₀ : ℝ) ^ (1 / Real.logb 2 (q₀ : ℝ)) := by
      have h1 : (2 : ℝ) ^ Real.logb 2 (q₀ : ℝ) = (q₀ : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) hq₀_pos
      nth_rw 1 [← h1]
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hlog2_pos.ne', Real.rpow_one]
    nth_rw 1 [h2eq]
    exact Real.rpow_le_rpow hq₀_pos.le (Nat.cast_le.mpr hq₀1.le) (one_div_nonneg.mpr hlog2_pos.le)
  exact hdiff_le.trans (diff_approx_rpow_lt hε₁ hε₂0 hη hμ_sub hq₀1 hq12 hclose_lt htwo hid)

/-- Under the hypotheses of Theorem 2.5, there exist thresholds `q₀ ≥ 2` and `Q_max ≥ 1` such
that any two `ε₂`-close `ε₁`-good approximation denominators `q₀ < q₁ < q₂` satisfy
`q₂ - q₁ ≤ Q_max`. -/
theorem exists_max_gap_goodApproxDens {α ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1) (hfin : irrationalityMeasure α ≠ ⊤)
    (hμ : 1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal) :
    ∃ (q₀ Q_max : ℕ), 2 ≤ q₀ ∧ 1 ≤ Q_max ∧
      ∀ {q₁ q₂ : ℕ}, q₀ < q₁ → q₁ < q₂ → (q₂ : ℝ) - (q₁ : ℝ) < (q₁ : ℝ) ^ ε₂ →
        q₁ ∈ goodApproxDens α ε₁ → q₂ ∈ goodApproxDens α ε₁ → q₂ - q₁ ≤ Q_max := by
  classical
  obtain ⟨q₀, η, hq₀_ge2, hη, hbound⟩ :=
    goodApproxDens_close_diff_bound hε₁ hε₂0 hε₂1 hfin hμ
  set μ : ℝ := (irrationalityMeasure α).toReal
  have h1m : 0 < 1 - ε₂ := sub_pos.mpr hε₂1
  have hμ_gt1 : 1 < μ := by
    have : 0 < ε₁ / (1 - ε₂) := div_pos hε₁ h1m
    linarith
  have hirr : Irrational α := by
    apply irrational_of_one_lt_irrationalityMeasure
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hμ_gt1
  have hs_gt : irrationalityMeasure α < ENNReal.ofReal (μ + η) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mpr (by linarith)
  have hF_fin : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-(μ + η))}.Finite :=
    finite_rat_of_gt_irrationalityMeasure hs_gt
  set F : Finset ℚ := hF_fin.toFinset
  set boundRat : ℚ → ℕ := fun r ↦ ⌈|α - (r : ℝ)|⁻¹ ^ (1 / (μ + η))⌉₊
  set Q_max : ℕ := max 1 (F.sup boundRat)
  refine ⟨q₀, Q_max, hq₀_ge2, le_max_left _ _, ?_⟩
  intro q₁ q₂ hq₀1 hq12 hclose_lt hq₁ hq₂
  obtain ⟨_, _, p₁, _, hp₁⟩ := mem_goodApproxDens_iff.mp hq₁
  obtain ⟨_, _, p₂, _, hp₂⟩ := mem_goodApproxDens_iff.mp hq₂
  have hd_pos : 0 < q₂ - q₁ := by omega
  have hd_posR : (0 : ℝ) < ((q₂ - q₁ : ℕ) : ℝ) := by exact_mod_cast hd_pos
  have hdiff := hbound hq₀1 hq12 hclose_lt hp₁.2 hp₂.2
  set r : ℚ := ((p₂ - p₁ : ℤ) : ℚ) / (((q₂ - q₁ : ℕ) : ℤ) : ℚ)
  have hr_cast : (r : ℝ) = ((p₂ - p₁ : ℤ) : ℝ) / ((q₂ - q₁ : ℕ) : ℝ) := by
    simp [r]
  have hr_abs_lt : |α - (r : ℝ)| < ((q₂ - q₁ : ℕ) : ℝ) ^ (-(μ + η)) := by
    rw [abs_sub_comm, hr_cast]
    exact hdiff
  have hr_den_le : r.den ≤ q₂ - q₁ := by
    have hmulQ : r * (((q₂ - q₁ : ℕ) : ℤ) : ℚ) = ((p₂ - p₁ : ℤ) : ℚ) := by
      dsimp only [r]
      exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.cast_ne_zero.mpr hd_pos.ne'))
    have hmulZ : r.num * ((q₂ - q₁ : ℕ) : ℤ) = (p₂ - p₁) * (r.den : ℤ) := by
      have h1 : ((r.num * ((q₂ - q₁ : ℕ) : ℤ) : ℤ) : ℚ) =
          (((p₂ - p₁) * (r.den : ℤ) : ℤ) : ℚ) := by
        push_cast
        calc (r.num : ℚ) * ((q₂ - q₁ : ℕ) : ℚ)
            = (r * (r.den : ℚ)) * ((q₂ - q₁ : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = (r * ((q₂ - q₁ : ℕ) : ℚ)) * (r.den : ℚ) := by ring
          _ = ((p₂ : ℚ) - (p₁ : ℚ)) * (r.den : ℚ) := by
                have := congrArg (· * (r.den : ℚ)) hmulQ
                push_cast at this
                exact this
      exact Int.cast_injective h1
    have habs_eq : r.num.natAbs * (q₂ - q₁) = r.den * (p₂ - p₁).natAbs := by
      have h1 := congrArg Int.natAbs hmulZ
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
      linarith
    have hdvd : r.den ∣ q₂ - q₁ :=
      r.reduced.symm.dvd_of_dvd_mul_left ⟨(p₂ - p₁).natAbs, habs_eq⟩
    exact Nat.le_of_dvd hd_pos hdvd
  have hr_mem_F : r ∈ F := by
    rw [Finite.mem_toFinset, mem_ofPred_eq]
    refine hr_abs_lt.trans_le ?_
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast r.pos) (by exact_mod_cast hr_den_le)
      (by linarith)
  have hr_ne_α : (r : ℝ) ≠ α := fun h ↦ hirr.ne_rat r h.symm
  have habs_pos : 0 < |α - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hr_ne_α.symm)
  have hd_le_bound : q₂ - q₁ ≤ boundRat r := by
    have hpow_pos : (0 : ℝ) < ((q₂ - q₁ : ℕ) : ℝ) ^ (μ + η) := by positivity
    have h1 : ((q₂ - q₁ : ℕ) : ℝ) ^ (μ + η) < |α - (r : ℝ)|⁻¹ := by
      rw [Real.rpow_neg hd_posR.le] at hr_abs_lt
      exact (lt_inv_comm₀ hpow_pos habs_pos).mpr hr_abs_lt
    have h2 := Real.rpow_le_rpow hpow_pos.le h1.le (one_div_nonneg.mpr (by linarith : 0 ≤ μ + η))
    rw [← Real.rpow_mul hd_posR.le, mul_one_div_cancel (by linarith : μ + η ≠ 0),
      Real.rpow_one] at h2
    rw [← Nat.ceil_natCast (R := ℝ) (q₂ - q₁)]
    exact Nat.ceil_mono h2
  exact hd_le_bound.trans ((Finset.le_sup hr_mem_F).trans (le_max_right _ _))

/-! ### Interval density and Theorem 2.5 growth rate -/

/-- Above the threshold `q₀`, any interval `(q₁, q₁ + ⌊q₁ ^ ε₂⌋]` contains at most `Q_max + 1`
denominators of `ε₁`-good approximations (where `+ 1` accounts for the possible endpoint
`q₂ - q₁ = q₁ ^ ε₂`). -/
theorem goodApproxDens_interval_ncard_le {α ε₁ ε₂ : ℝ} {q₀ Q_max : ℕ}
    (hgap : ∀ {q₁ q₂ : ℕ}, q₀ < q₁ → q₁ < q₂ → (q₂ : ℝ) - (q₁ : ℝ) < (q₁ : ℝ) ^ ε₂ →
      q₁ ∈ goodApproxDens α ε₁ → q₂ ∈ goodApproxDens α ε₁ → q₂ - q₁ ≤ Q_max)
    {q₁ : ℕ} (hq₀ : q₀ < q₁) (hq₁ : q₁ ∈ goodApproxDens α ε₁) :
    (goodApproxDens α ε₁ ∩ Set.Ioc q₁ (q₁ + ⌊(q₁ : ℝ) ^ ε₂⌋₊)).ncard ≤ Q_max + 1 := by
  have hsub : goodApproxDens α ε₁ ∩ Set.Ioc q₁ (q₁ + ⌊(q₁ : ℝ) ^ ε₂⌋₊) ⊆
      Set.Ioc q₁ (q₁ + Q_max) ∪ {q₁ + ⌊(q₁ : ℝ) ^ ε₂⌋₊} := by
    intro q₂ ⟨hq₂, hq12, hq₂_le⟩
    have hd_le_floor : ((q₂ - q₁ : ℕ) : ℝ) ≤ (⌊(q₁ : ℝ) ^ ε₂⌋₊ : ℝ) := by
      exact_mod_cast (by omega : q₂ - q₁ ≤ ⌊(q₁ : ℝ) ^ ε₂⌋₊)
    have hd_le_rpow : ((q₂ - q₁ : ℕ) : ℝ) ≤ (q₁ : ℝ) ^ ε₂ :=
      hd_le_floor.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg q₁) ε₂))
    rcases lt_or_eq_of_le hd_le_rpow with hd_lt | hd_eq
    · left
      have hclose_lt : (q₂ : ℝ) - (q₁ : ℝ) < (q₁ : ℝ) ^ ε₂ := by
        rwa [← Nat.cast_sub hq12.le]
      have hdiff := hgap hq₀ hq12 hclose_lt hq₁ hq₂
      exact ⟨hq12, by omega⟩
    · right
      rw [mem_singleton_iff]
      have hfloor_eq : ⌊(q₁ : ℝ) ^ ε₂⌋₊ = q₂ - q₁ := by
        rw [← hd_eq, Nat.floor_natCast]
      omega
  have hfin : (Set.Ioc q₁ (q₁ + Q_max) ∪ {q₁ + ⌊(q₁ : ℝ) ^ ε₂⌋₊}).Finite :=
    (Set.finite_Ioc _ _).union (Set.finite_singleton _)
  calc (goodApproxDens α ε₁ ∩ Set.Ioc q₁ (q₁ + ⌊(q₁ : ℝ) ^ ε₂⌋₊)).ncard
      ≤ (Set.Ioc q₁ (q₁ + Q_max) ∪ {q₁ + ⌊(q₁ : ℝ) ^ ε₂⌋₊}).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ (Set.Ioc q₁ (q₁ + Q_max)).ncard + ({q₁ + ⌊(q₁ : ℝ) ^ ε₂⌋₊} : Set ℕ).ncard :=
        Set.ncard_union_le _ _
    _ = Q_max + 1 := by
        rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc, Nat.add_sub_cancel_left,
          Set.ncard_singleton]

private theorem nth_step_lower_bound {Q : Set ℕ} (hQ : Q.Infinite) {k M B : ℕ}
    (hcard : (Q ∩ Set.Ioc (Nat.nth (· ∈ Q) k) (Nat.nth (· ∈ Q) k + M)).ncard ≤ B) :
    Nat.nth (· ∈ Q) k + M < Nat.nth (· ∈ Q) (k + B + 1) := by
  by_contra hle
  push Not at hle
  set x := Nat.nth (· ∈ Q)
  have hx_inj : Function.Injective x := Nat.nth_injective hQ
  have hsub : x '' Set.Icc (k + 1) (k + B + 1) ⊆ Q ∩ Set.Ioc (x k) (x k + M) := by
    rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩
    refine ⟨Nat.nth_mem_of_infinite hQ j, ?_, ?_⟩
    · exact (Nat.nth_lt_nth hQ).mpr (by omega)
    · exact ((Nat.nth_le_nth hQ).mpr hj2).trans hle
  have hfin : (Q ∩ Set.Ioc (x k) (x k + M)).Finite :=
    (Set.finite_Ioc _ _).inter_of_right Q
  have hle_card := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_image_of_injective _ hx_inj, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Nat.card_Icc] at hle_card
  omega

private theorem rpow_succ_sub_le (p : ℝ) (m : ℕ) :
    (m + 2 : ℝ) ^ p - (m + 1 : ℝ) ^ p ≤
      ((⌈p⌉₊ : ℝ) * (2 : ℝ) ^ ⌈p⌉₊) * (m + 1 : ℝ) ^ (p - 1) := by
  set m1 : ℝ := (m + 1 : ℝ)
  have hm1_pos : 0 < m1 := by dsimp only [m1]; positivity
  have hm1_ge1 : 1 ≤ m1 := by dsimp only [m1]; linarith [Nat.cast_nonneg (α := ℝ) m]
  set u : ℝ := 1 / m1
  have hu_pos : 0 < u := one_div_pos.mpr hm1_pos
  have hu_le1 : u ≤ 1 := div_le_one_of_le₀ hm1_ge1 hm1_pos.le
  set N : ℕ := ⌈p⌉₊
  have hp_le_N : p ≤ (N : ℝ) := Nat.le_ceil p
  have h1u_ge1 : 1 ≤ 1 + u := by linarith
  have h1u_le2 : 1 + u ≤ 2 := by linarith
  have hrpow_le : (1 + u) ^ p ≤ (1 + u) ^ N := by
    calc (1 + u) ^ p
        ≤ (1 + u) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h1u_ge1 hp_le_N
      _ = (1 + u) ^ N := Real.rpow_natCast _ _
  have hgeom : (1 + u) ^ N - 1 ≤ u * ((N : ℝ) * (2 : ℝ) ^ N) := by
    have htel : (1 + u) ^ N - 1 = u * ∑ i ∈ Finset.range N, (1 + u) ^ i := by
      have h1 := geom_sum_mul (1 + u) N
      have h2 : (1 + u) - 1 = u := by ring
      rw [h2] at h1
      linarith
    rw [htel]
    refine mul_le_mul_of_nonneg_left ?_ hu_pos.le
    calc ∑ i ∈ Finset.range N, (1 + u) ^ i
        ≤ ∑ _i ∈ Finset.range N, (2 : ℝ) ^ N := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i ≤ N := (Finset.mem_range.mp hi).le
          calc (1 + u) ^ i
              ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ (by linarith) h1u_le2 i
            _ ≤ (2 : ℝ) ^ N := pow_right_mono₀ (by norm_num) hi_lt
      _ = (N : ℝ) * (2 : ℝ) ^ N := by simp
  have hm2_eq : (m + 2 : ℝ) = m1 * (1 + u) := by
    dsimp only [u, m1]
    field_simp [hm1_pos.ne']
    ring
  calc (m + 2 : ℝ) ^ p - (m + 1 : ℝ) ^ p
      = (m1 * (1 + u)) ^ p - m1 ^ p := by rw [hm2_eq]
    _ = m1 ^ p * ((1 + u) ^ p - 1) := by
        rw [Real.mul_rpow hm1_pos.le (by linarith)]
        ring
    _ ≤ m1 ^ p * (u * ((N : ℝ) * (2 : ℝ) ^ N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hm1_pos.le _)
    _ = ((N : ℝ) * (2 : ℝ) ^ N) * (m1 ^ p * (m1 ^ (1 : ℝ))⁻¹) := by
        dsimp only [u]
        rw [Real.rpow_one, one_div]
        ring
    _ = ((N : ℝ) * (2 : ℝ) ^ N) * m1 ^ (p - 1) := by
        rw [← Real.rpow_neg hm1_pos.le, ← Real.rpow_add hm1_pos, ← sub_eq_add_neg]

/-- **Theorem 2.5 (`\label{thm:a}`, Good approximations are rare)**: if `α, ε₁, ε₂ > 0` satisfy
`ε₂ < 1`, `irrationalityMeasure α ≠ ⊤`, and `1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal`,
then the `n`-th denominator of an `ε₁`-good rational approximation to `α` grows at least as fast
as `c * n ^ (1 / (1 - ε₂))` for a constant `c > 0`. -/
theorem goodApproxDens_nth_growth {α ε₁ ε₂ : ℝ} (hα : 0 < α) (hε₁ : 0 < ε₁)
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1) (hfin : irrationalityMeasure α ≠ ⊤)
    (hμ : 1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (1 / (1 - ε₂)) ≤ (Nat.nth (· ∈ goodApproxDens α ε₁) n : ℝ) := by
  have hQ_inf : (goodApproxDens α ε₁).Infinite := goodApproxDens_infinite hα hε₁ hfin
  obtain ⟨q₀, Q_max, _, _, hgap⟩ :=
    exists_max_gap_goodApproxDens hε₁ hε₂0 hε₂1 hfin hμ
  set x : ℕ → ℕ := Nat.nth (· ∈ goodApproxDens α ε₁)
  have hx_strict : StrictMono x := Nat.nth_strictMono hQ_inf
  set S : ℕ := Q_max + 2
  have hS_pos : 0 < S := by omega
  have h1m : 0 < 1 - ε₂ := sub_pos.mpr hε₂1
  set p : ℝ := 1 / (1 - ε₂)
  have hp_gt1 : 1 < p := (one_lt_div h1m).mpr (by linarith)
  set k₀ : ℕ := max (q₀ + 1) ⌈(2 : ℝ) ^ (1 / ε₂)⌉₊
  have hk₀_gt_q₀ : q₀ < k₀ := lt_of_lt_of_le (Nat.lt_succ_self q₀) (le_max_left _ _)
  have hk₀_ge_two : (2 : ℝ) ^ (1 / ε₂) ≤ (k₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (q₀ + 1) _)
  set C : ℝ := (⌈p⌉₊ : ℝ) * (2 : ℝ) ^ ⌈p⌉₊
  have hC_pos : 0 < C := by
    have : 1 ≤ ⌈p⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    positivity
  set a : ℝ := min (x k₀ : ℝ) (((1 / 2) / C) ^ (1 / (1 - ε₂)))
  have hx0_pos : (0 : ℝ) < (x k₀ : ℝ) := by
    have : q₀ < x k₀ := hk₀_gt_q₀.trans_le (hx_strict.id_le k₀)
    exact_mod_cast (by omega : 0 < x k₀)
  have ha_pos : 0 < a := lt_min hx0_pos (Real.rpow_pos_of_pos (by positivity) _)
  have ha_step : a * C ≤ (1 / 2) * a ^ ε₂ := by
    have ha_le : a ≤ ((1 / 2) / C) ^ (1 / (1 - ε₂)) := min_le_right _ _
    have hpow := Real.rpow_le_rpow ha_pos.le ha_le h1m.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1m.ne', Real.rpow_one] at hpow
    have hmul : a ^ (1 - ε₂) * C ≤ 1 / 2 := (le_div_iff₀ hC_pos).mp hpow
    have hexp : (1 - ε₂) + ε₂ = 1 := by ring
    calc a * C
        = a ^ (1 : ℝ) * C := by rw [Real.rpow_one]
      _ = a ^ ((1 - ε₂) + ε₂) * C := by rw [hexp]
      _ = (a ^ (1 - ε₂) * a ^ ε₂) * C := by rw [Real.rpow_add ha_pos]
      _ = (a ^ (1 - ε₂) * C) * a ^ ε₂ := by ring
      _ ≤ (1 / 2) * a ^ ε₂ := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg ha_pos.le _)
  have hblock : ∀ m : ℕ, a * (m + 1 : ℝ) ^ p ≤ (x (k₀ + m * S) : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, zero_mul, add_zero]
      exact min_le_left _ _
    | succ m ih =>
      set k := k₀ + m * S
      have hk_ge_k₀ : k₀ ≤ k := Nat.le_add_right _ _
      have hxk_gt_q₀ : q₀ < x k := hk₀_gt_q₀.trans_le (hk_ge_k₀.trans (hx_strict.id_le k))
      have hxk_in : x k ∈ goodApproxDens α ε₁ := Nat.nth_mem_of_infinite hQ_inf k
      have hcard := goodApproxDens_interval_ncard_le hgap hxk_gt_q₀ hxk_in
      have hstep_nat : x k + ⌊(x k : ℝ) ^ ε₂⌋₊ < x (k + S) := by
        have h1 := nth_step_lower_bound hQ_inf hcard
        dsimp only [S]
        rwa [← Nat.add_assoc]
      have hxk_ge_2pow : (2 : ℝ) ^ (1 / ε₂) ≤ (x k : ℝ) := by
        refine hk₀_ge_two.trans ?_
        exact_mod_cast hk_ge_k₀.trans (hx_strict.id_le k)
      have hxk_rpow_ge2 : (2 : ℝ) ≤ (x k : ℝ) ^ ε₂ := by
        have h1 := Real.rpow_le_rpow (by positivity) hxk_ge_2pow hε₂0.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε₂0.ne', Real.rpow_one] at h1
      have hstep_real : (x k : ℝ) + (1 / 2) * (x k : ℝ) ^ ε₂ ≤ (x (k + S) : ℝ) := by
        have h1 : ((x k + ⌊(x k : ℝ) ^ ε₂⌋₊ : ℕ) : ℝ) ≤ (x (k + S) : ℝ) := by
          exact_mod_cast hstep_nat.le
        push_cast at h1
        linarith [Nat.sub_one_lt_floor ((x k : ℝ) ^ ε₂)]
      have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hexp_id : p - 1 = p * ε₂ := by
        dsimp only [p]
        field_simp [h1m.ne']
        ring
      have hih_rpow : a ^ ε₂ * (m + 1 : ℝ) ^ (p * ε₂) ≤ (x k : ℝ) ^ ε₂ := by
        have h1 := Real.rpow_le_rpow (by positivity) ih hε₂0.le
        rwa [Real.mul_rpow ha_pos.le (Real.rpow_nonneg hm1_pos.le _),
          ← Real.rpow_mul hm1_pos.le] at h1
      have hdiff_p := rpow_succ_sub_le p m
      have hinc : a * ((m + 2 : ℝ) ^ p - (m + 1 : ℝ) ^ p) ≤ (1 / 2) * (x k : ℝ) ^ ε₂ := by
        calc a * ((m + 2 : ℝ) ^ p - (m + 1 : ℝ) ^ p)
            ≤ a * (C * (m + 1 : ℝ) ^ (p - 1)) :=
              mul_le_mul_of_nonneg_left hdiff_p ha_pos.le
          _ = (a * C) * (m + 1 : ℝ) ^ (p * ε₂) := by rw [hexp_id]; ring
          _ ≤ ((1 / 2) * a ^ ε₂) * (m + 1 : ℝ) ^ (p * ε₂) :=
              mul_le_mul_of_nonneg_right ha_step (Real.rpow_nonneg hm1_pos.le _)
          _ = (1 / 2) * (a ^ ε₂ * (m + 1 : ℝ) ^ (p * ε₂)) := by ring
          _ ≤ (1 / 2) * (x k : ℝ) ^ ε₂ := by linarith
      have hcast_succ : ((m + 1 : ℕ) : ℝ) + 1 = (m + 2 : ℝ) := by push_cast; ring
      have hk_succ : k₀ + (m + 1) * S = k + S := by dsimp only [k]; ring
      rw [hcast_succ, hk_succ]
      linarith
  set B : ℝ := ((k₀ + S : ℕ) : ℝ) ^ p
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k₀ + S)) _
  refine ⟨min (a / B) (1 / B), lt_min (div_pos ha_pos hB_pos) (one_div_pos.mpr hB_pos), ?_⟩
  intro n hn1
  by_cases hn_small : n < k₀ + S
  · have hxn_ge1 : (1 : ℝ) ≤ (x n : ℝ) := by exact_mod_cast hn1.trans (hx_strict.id_le n)
    have hnp_le_B : (n : ℝ) ^ p ≤ B :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_small.le) (by linarith)
    calc min (a / B) (1 / B) * (n : ℝ) ^ p
        ≤ (1 / B) * B :=
          mul_le_mul (min_le_right _ _) hnp_le_B (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (one_div_nonneg.mpr hB_pos.le)
      _ = 1 := one_div_mul_cancel hB_pos.ne'
      _ ≤ (x n : ℝ) := hxn_ge1
  · push Not at hn_small
    set m : ℕ := (n - k₀) / S
    have hkm_le_n : k₀ + m * S ≤ n := by
      have hdiv : (n - k₀) / S * S ≤ n - k₀ := Nat.div_mul_le_self (n - k₀) S
      dsimp only [m]
      omega
    have hn_lt_succ : n < (m + 1) * (k₀ + S) := by
      have hrem : n - k₀ < ((n - k₀) / S) * S + S := Nat.lt_div_mul_add hS_pos
      have hk_le : k₀ ≤ m * k₀ + k₀ := Nat.le_add_left k₀ (m * k₀)
      have hmul : (m + 1) * (k₀ + S) = m * k₀ + k₀ + m * S + S := by ring
      rw [hmul]
      dsimp only [m] at hk_le ⊢
      omega
    have hnp_le : (n : ℝ) ^ p ≤ (m + 1 : ℝ) ^ p * B := by
      have h1 : (n : ℝ) ≤ (m + 1 : ℝ) * ((k₀ + S : ℕ) : ℝ) := by
        exact_mod_cast hn_lt_succ.le
      calc (n : ℝ) ^ p
          ≤ ((m + 1 : ℝ) * ((k₀ + S : ℕ) : ℝ)) ^ p :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) h1 (by linarith)
        _ = (m + 1 : ℝ) ^ p * B :=
            Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
    have hxn_ge : (x (k₀ + m * S) : ℝ) ≤ (x n : ℝ) := by
      exact_mod_cast hx_strict.monotone hkm_le_n
    calc min (a / B) (1 / B) * (n : ℝ) ^ p
        ≤ (a / B) * ((m + 1 : ℝ) ^ p * B) :=
          mul_le_mul (min_le_left _ _) hnp_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (div_nonneg ha_pos.le hB_pos.le)
      _ = a * (m + 1 : ℝ) ^ p := by field_simp [hB_pos.ne']
      _ ≤ (x (k₀ + m * S) : ℝ) := hblock m
      _ ≤ (x n : ℝ) := hxn_ge

/-- One-indexed version of Theorem 2.5: the `n`-th element (`n ≥ 1`) of
`goodApproxDens α ε₁` (namely `Nat.nth (· ∈ goodApproxDens α ε₁) (n - 1)`) grows at least as
fast as `c * n ^ (1 / (1 - ε₂))`. -/
theorem goodApproxDens_nth_growth_one_indexed {α ε₁ ε₂ : ℝ} (hα : 0 < α) (hε₁ : 0 < ε₁)
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1) (hfin : irrationalityMeasure α ≠ ⊤)
    (hμ : 1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (1 / (1 - ε₂)) ≤ (Nat.nth (· ∈ goodApproxDens α ε₁) (n - 1) : ℝ) := by
  have hQ_inf : (goodApproxDens α ε₁).Infinite := goodApproxDens_infinite hα hε₁ hfin
  obtain ⟨c, hc_pos, hgrowth⟩ := goodApproxDens_nth_growth hα hε₁ hε₂0 hε₂1 hfin hμ
  have h1m : 0 < 1 - ε₂ := sub_pos.mpr hε₂1
  set p : ℝ := 1 / (1 - ε₂)
  have hp_pos : 0 < p := one_div_pos.mpr h1m
  refine ⟨min (c / (2 : ℝ) ^ p) (1 : ℝ), lt_min (div_pos hc_pos (by positivity)) zero_lt_one, ?_⟩
  intro n hn1
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp only [Nat.cast_one, Real.one_rpow, mul_one, Nat.sub_self]
    have hpos : 0 < Nat.nth (· ∈ goodApproxDens α ε₁) 0 :=
      (mem_goodApproxDens_iff.mp (Nat.nth_mem_of_infinite hQ_inf 0)).2.1
    exact (min_le_right _ _).trans (by exact_mod_cast hpos)
  · have hsub_pos : 1 ≤ n - 1 := by omega
    have htwo_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
    have hpow_le : (n : ℝ) ^ p ≤ (2 : ℝ) ^ p * ((n - 1 : ℕ) : ℝ) ^ p := by
      calc (n : ℝ) ^ p
          ≤ (2 * ((n - 1 : ℕ) : ℝ)) ^ p :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) htwo_le hp_pos.le
        _ = (2 : ℝ) ^ p * ((n - 1 : ℕ) : ℝ) ^ p :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    calc min (c / (2 : ℝ) ^ p) 1 * (n : ℝ) ^ p
        ≤ (c / (2 : ℝ) ^ p) * ((2 : ℝ) ^ p * ((n - 1 : ℕ) : ℝ) ^ p) :=
          mul_le_mul (min_le_left _ _) hpow_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (div_nonneg hc_pos.le (by positivity))
      _ = c * ((n - 1 : ℕ) : ℝ) ^ p := by field_simp [(by positivity : (2 : ℝ) ^ p ≠ 0)]
      _ ≤ (Nat.nth (· ∈ goodApproxDens α ε₁) (n - 1) : ℝ) := hgrowth (n - 1) hsub_pos

/-! ### Summability over subsets of good approximations -/

/-- For any subset `T ⊆ goodApproxDens α ε₁` and any exponent `γ > 1 - ε₂` (under the hypotheses
of Theorem 2.5), the series `∑_{q ∈ T} q ^ (-γ)` is summable. -/
theorem summable_rpow_neg_of_subset_goodApproxDens {α ε₁ ε₂ γ : ℝ} (hα : 0 < α)
    (hε₁ : 0 < ε₁) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hfin : irrationalityMeasure α ≠ ⊤)
    (hμ : 1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal)
    {T : Set ℕ} (hT : T ⊆ goodApproxDens α ε₁) (hγ : 1 - ε₂ < γ) :
    Summable (fun q : T ↦ ((q : ℕ) : ℝ) ^ (-γ)) := by
  by_cases hTfin : T.Finite
  · have : Finite T := hTfin.to_subtype
    exact Summable.of_finite
  · have hTinf : T.Infinite := hTfin
    set Q := goodApproxDens α ε₁
    let f : ℕ → T := fun n ↦ ⟨Nat.nth (· ∈ T) n, Nat.nth_mem_of_infinite hTinf n⟩
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have heq : Nat.nth (· ∈ T) m = Nat.nth (· ∈ T) n := congrArg Subtype.val hmn
      exact (Nat.nth_injective hTinf) heq
    have hf_surj : Function.Surjective f := by
      classical
      rintro ⟨q, hq⟩
      exact ⟨Nat.count (· ∈ T) q, Subtype.ext (Nat.nth_count hq)⟩
    let e : ℕ ≃ T := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    rw [← e.summable_iff]
    obtain ⟨c, hc_pos, hgrowth⟩ := goodApproxDens_nth_growth hα hε₁ hε₂0 hε₂1 hfin hμ
    have h1m : 0 < 1 - ε₂ := sub_pos.mpr hε₂1
    have hγ_pos : 0 < γ := h1m.trans hγ
    have hcomp_exp : 1 < γ / (1 - ε₂) := (one_lt_div h1m).mpr hγ
    have hbase_sum : Summable (fun n : ℕ ↦ c ^ (-γ) * (n : ℝ) ^ (-(γ / (1 - ε₂)))) := by
      have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (γ / (1 - ε₂)))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr hcomp_exp
      have h2 : ∀ n : ℕ, (n : ℝ) ^ (-(γ / (1 - ε₂))) = ((n : ℝ) ^ (γ / (1 - ε₂)))⁻¹ :=
        fun n ↦ Real.rpow_neg (Nat.cast_nonneg n) _
      simp_rw [h2]
      exact h1.mul_left _
    rw [← summable_nat_add_iff 1] at hbase_sum ⊢
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun n ↦ ?_)
      hbase_sum
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hnth_le : Nat.nth (· ∈ Q) (n + 1) ≤ Nat.nth (· ∈ T) (n + 1) := by
      refine Nat.nth_le_of_strictMonoOn_of_mapsTo _ ?_ ((Nat.nth_strictMono hTinf).strictMonoOn _)
      intro k _
      exact hT (Nat.nth_mem_of_infinite hTinf k)
    have hlow : c * ((n + 1 : ℕ) : ℝ) ^ (1 / (1 - ε₂)) ≤
        ((Nat.nth (· ∈ T) (n + 1) : ℕ) : ℝ) :=
      (hgrowth (n + 1) hn1).trans (by exact_mod_cast hnth_le)
    have hlow_pos : 0 < c * ((n + 1 : ℕ) : ℝ) ^ (1 / (1 - ε₂)) := by positivity
    calc ((f (n + 1) : ℕ) : ℝ) ^ (-γ)
        ≤ (c * ((n + 1 : ℕ) : ℝ) ^ (1 / (1 - ε₂))) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos hlow_pos hlow (by linarith)
      _ = c ^ (-γ) * (((n + 1 : ℕ) : ℝ) ^ (1 / (1 - ε₂))) ^ (-γ) :=
          Real.mul_rpow hc_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = c ^ (-γ) * ((n + 1 : ℕ) : ℝ) ^ (-(γ / (1 - ε₂))) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 2
          ring

/-- Unconditional non-degenerate joint-hypothesis witness for `goodApproxDens_nth_growth` at
`α = Real.goldenRatio`, `ε₁ = 1 / 4`, and `ε₂ = 1 / 2`, where `μ(Real.goldenRatio) = 2 > 3 / 2`. -/
theorem goodApproxDens_nth_growth_goldenRatio :
    0 < Real.goldenRatio ∧
      irrationalityMeasure Real.goldenRatio ≠ ⊤ ∧
      1 + (1 / 4 : ℝ) / (1 - (1 / 2 : ℝ)) <
        (irrationalityMeasure Real.goldenRatio).toReal ∧
      ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (2 : ℝ) ≤
          (Nat.nth (· ∈ goodApproxDens Real.goldenRatio (1 / 4)) n : ℝ) := by
  have hα : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hμ_eq : irrationalityMeasure Real.goldenRatio = 2 := by
    rw [irrationalityMeasure_def, ← Real.ofContFract_one_one,
      Real.irrationalityExponent_ofContFract_one_one]
  have hfin : irrationalityMeasure Real.goldenRatio ≠ ⊤ := by
    rw [hμ_eq]
    exact ENNReal.ofNat_ne_top
  have hμ : 1 + (1 / 4 : ℝ) / (1 - (1 / 2 : ℝ)) <
      (irrationalityMeasure Real.goldenRatio).toReal := by
    rw [hμ_eq, ENNReal.toReal_ofNat]
    norm_num
  obtain ⟨c, hc_pos, hgrowth⟩ :=
    goodApproxDens_nth_growth hα (by norm_num) (by norm_num) (by norm_num) hfin hμ
  refine ⟨hα, hfin, hμ, c, hc_pos, fun n hn ↦ ?_⟩
  have hexp : (1 / (1 - (1 / 2 : ℝ)) : ℝ) = 2 := by norm_num
  rw [← hexp]
  exact hgrowth n hn

end Papers.arxiv_2208_13356

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Papers.arxiv_2210_07306.Defs
public import Papers.arxiv_2210_07306.DipsPhase
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2210_07306.AsymptoticFormula
import Papers.arxiv_2210_07306.BoundaryValues
import Papers.arxiv_2210_07306.CheckersYoungBijection

/-!
# Positions of Dips in Feynman Checkers and Sharpness of the Outer-Peak Bound

This module formalizes the remaining Section 5 results and Section 1 Remark 1 of Fedor Kuyanov
and Alexey Slizkov, *"Feynman checkers: number-theoretic properties"* (`arXiv:2210.07306v1`),
under standard Lean axioms:

1. **§5, Lemma 2 & Parity Erratum**:
   - Under the standing odd-parity condition `∀ᶠ t, Odd (xSeq t + t)`, the dip decay condition
     `SatisfiesDipLim (-1 / 2) m T xSeq` is equivalent to `gammaSeq m T xSeq → 0`
     (`satisfiesDipLim_iff_tendsto_gammaSeq_of_odd`).
   - Without odd parity, `tildeA1 (x_t, t, m, 1) = 0` identically when `x_t + t` is even, so
     `SatisfiesDipLim (-1 / 2) m T xSeq` can hold while `gammaSeq m T xSeq ↛ 0`
     (`not_satisfiesDipLim_iff_gammaSeq_without_parity`).
2. **§5, Theorem 5**:
   - Exact characterization of dips of order `T` at depth `-1 / 2` and width `1 / 2` for
     `0 < m`, `ε ≤ 1 / m`, `1 ≤ T` (`isDipEps1_iff` and `isDip_iff`).
3. **§5, Proposition 5 & §1, Remark 1**:
   - Sharpness of the lower velocity threshold `1 / √(1 + m² ε²)` for sign alternation of `ã_1`
     (`exists_sign_ne_below_peak_eps1`, `exists_sign_ne_below_peak`,
     `exists_sign_ne_below_peak_lattice`) and sharpness of `3 + 2√2` in Theorem 1
     (`exists_young_outside_counterexample_below_bound`,
     `card_oddCornerYoungDiagrams_counterexample_below_bound`).

## Main declarations

- `Papers.arxiv_2210_07306.tendsto_sqrt_mul_tildeA1_diff_sub_leading`
- `Papers.arxiv_2210_07306.satisfiesDipLim_iff_tendsto_gammaSeq_of_odd`
- `Papers.arxiv_2210_07306.not_satisfiesDipLim_iff_gammaSeq_without_parity`
- `Papers.arxiv_2210_07306.isDipEps1_iff`
- `Papers.arxiv_2210_07306.isDip_iff`
- `Papers.arxiv_2210_07306.exists_nonzero_sign_ne_below_peak_eps1`
- `Papers.arxiv_2210_07306.exists_sign_ne_below_peak_eps1`
- `Papers.arxiv_2210_07306.exists_sign_ne_below_peak`
- `Papers.arxiv_2210_07306.exists_sign_ne_below_peak_lattice`
- `Papers.arxiv_2210_07306.exists_young_outside_counterexample_below_bound`
- `Papers.arxiv_2210_07306.card_oddCornerYoungDiagrams_counterexample_below_bound`

## Source correspondence

- §5, Lemma 2: `tendsto_sqrt_mul_tildeA1_diff_sub_leading`,
  `satisfiesDipLim_iff_tendsto_gammaSeq_of_odd`, `not_satisfiesDipLim_iff_gammaSeq_without_parity`.
- §5, Theorem 5: `isDipEps1_iff`, `isDip_iff`.
- §5, Proposition 5:
  `exists_nonzero_sign_ne_below_peak_eps1`, `exists_sign_ne_below_peak_eps1`,
  `exists_sign_ne_below_peak`, `exists_sign_ne_below_peak_lattice`.
- §1, Remark 1 (`\label{young-outside-theorem}` sharpness):
  `exists_young_outside_counterexample_below_bound`,
  `card_oddCornerYoungDiagrams_counterexample_below_bound`.

## Formalization Notes

- In §5, Lemma 2 (`\label{dips-gamma-lemma}`, `arXiv:2210.07306v1`, line 399), the equivalence
  between `ã_1(x_t, t, m) - ã_1(x_t - 2T, t, m) = o(t^(-1/2))` and `γ_t → 0` fails without the
  assumption that `(x_t + t)` is eventually odd: when `x_t + t` is even, `ã_1` vanishes identically
  so the decay condition holds trivially even when `γ_t ↛ 0`
  (`not_satisfiesDipLim_iff_gammaSeq_without_parity`). Restricting to eventually odd `x_t + t`
  recovers the equivalence (`satisfiesDipLim_iff_tendsto_gammaSeq_of_odd`), and Theorem 5
  (`isDipEps1_iff`, `isDip_iff`) still holds unconditionally because `IsDipEps1` quantifies over
  all sequences `x_t = v t + o(t^(1/2))`.
- In §5, Proposition 5 (`\label{lowerbound-sharpness-proposition}`, `arXiv:2210.07306v1`, line 384),
  the divisibility condition is written `(x + t)/ε ∤ 2`; from the proof and Theorem 3 the
  intended condition is that `(x + t)/ε` is an odd
  integer (not divisible by `2`).
-/

public section

namespace Papers.arxiv_2210_07306

open Asymptotics Filter

/-! ### Auxiliary asymptotics and asymptotic bridge for `ã_1` -/

private lemma isLittleO_neg_half_iff_tendsto {f : ℕ → ℝ} :
    f =o[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(1 / 2 : ℝ))) ↔
      Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / 2 : ℝ) * f t) Filter.atTop (nhds 0) := by
  have hne : ∀ᶠ t : ℕ in Filter.atTop, (t : ℝ) ^ (-(1 / 2 : ℝ)) = 0 → f t = 0 := by
    filter_upwards [eventually_gt_atTop 0] with t ht ht0
    exact absurd ht0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _).ne'
  rw [isLittleO_iff_tendsto' hne]
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [Real.rpow_neg ht_pos.le, div_inv_eq_mul, mul_comm]

private lemma isLittleO_const_neg_half {C : ℝ} :
    (fun _ : ℕ ↦ C) =o[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with t ht ht0
    exact absurd ht0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _).ne'),
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul |C|)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
    Real.rpow_neg ht_pos.le, div_eq_mul_inv, one_div, mul_comm]

private lemma one_sub_one_add_sq_mul_sq_pos {m v : ℝ}
    (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2))) :
    0 < 1 - (1 + m ^ 2) * v ^ 2 := by
  have hm1 : 0 < 1 + m ^ 2 := by positivity
  have hneg : -1 / Real.sqrt (1 + m ^ 2) = -(1 / Real.sqrt (1 + m ^ 2)) := neg_div _ _
  have habs : |v| < 1 / Real.sqrt (1 + m ^ 2) := abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩
  have hv_sq : v ^ 2 < 1 / (1 + m ^ 2) := by
    have hmul := mul_lt_mul'' habs habs (abs_nonneg v) (abs_nonneg v)
    rwa [← sq, sq_abs, ← sq, div_pow, one_pow, Real.sq_sqrt hm1.le] at hmul
  linarith [(lt_div_iff₀' hm1).mp hv_sq]

private lemma tendsto_sqrt_mul_tildeA1_sub_leading {m v : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)))
    {xSeq : ℕ → ℤ} (hx : IsDipSeq (1 / 2) v xSeq)
    (hodd : ∀ᶠ t : ℕ in Filter.atTop, Odd (xSeq t + (t : ℤ))) :
    Filter.Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
        Real.sqrt (2 * m / Real.pi) * (1 - (1 + m ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) *
          Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1)) Filter.atTop (nhds 0) := by
  have hneg : -1 / Real.sqrt (1 + m ^ 2) = -(1 / Real.sqrt (1 + m ^ 2)) := neg_div _ _
  have habs_v : |v| < 1 / Real.sqrt (1 + m ^ 2) := abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩
  set δv : ℝ := (1 / Real.sqrt (1 + m ^ 2) - |v|) / 2
  have hδv : 0 < δv := by dsimp [δv]; linarith
  obtain ⟨C₀, hC₀, C, hC, hasymp⟩ := asymptotic_a1_proposition_eps1 hδv
  have hev_u : ∀ᶠ t : ℕ in Filter.atTop,
      |(xSeq t : ℝ)| / (t : ℝ) < 1 / Real.sqrt (1 + m ^ 2) - δv := by
    filter_upwards [eventually_gt_atTop 0,
      (hx.tendsto_div (by norm_num)).eventually (Metric.ball_mem_nhds v hδv)] with t ht hball
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    rw [Real.dist_eq, abs_lt] at hball
    rw [← abs_of_pos ht_pos, ← abs_div]
    have habs_ut : |(xSeq t : ℝ) / (t : ℝ)| ≤ |v| + |(xSeq t : ℝ) / (t : ℝ) - v| := by
      calc |(xSeq t : ℝ) / (t : ℝ)| = |v + ((xSeq t : ℝ) / (t : ℝ) - v)| := by ring_nf
        _ ≤ |v| + |(xSeq t : ℝ) / (t : ℝ) - v| := abs_add_le _ _
    have habs_diff : |(xSeq t : ℝ) / (t : ℝ) - v| < δv := abs_lt.mpr hball
    dsimp [δv] at habs_diff ⊢
    linarith
  have hev_t : ∀ᶠ t : ℕ in Filter.atTop, C₀ / m < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C₀ / m))
  have hrem_lim : Filter.Tendsto (fun t : ℕ ↦ (C / m ^ (1 / 2 : ℝ)) * (t : ℝ) ^ (-1 : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop).const_mul
      (C / m ^ (1 / 2 : ℝ))
  have herr1 : Filter.Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ (1 / 2 : ℝ) * (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
        Real.sqrt (2 * m / Real.pi) *
          ((t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
          Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1))) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrem_lim
    filter_upwards [eventually_gt_atTop 0, hodd, hev_u, hev_t] with t ht hodd_t hu_t ht_lo
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hbound := hasymp hm0 hm1 hodd_t hu_t ht_lo
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    calc (t : ℝ) ^ (1 / 2 : ℝ) * |tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 - _|
        ≤ (t : ℝ) ^ (1 / 2 : ℝ) * (C / (m ^ (1 / 2 : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ht_pos.le _)
      _ = (C / m ^ (1 / 2 : ℝ)) * (t : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg ht_pos.le]
          have hpow : (t : ℝ) ^ (3 / 2 : ℝ) = (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) := by
            calc (t : ℝ) ^ (3 / 2 : ℝ) = (t : ℝ) ^ ((1 / 2 : ℝ) + 1) := by norm_num
              _ = (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (1 : ℝ) := Real.rpow_add ht_pos _ _
              _ = (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) := by rw [Real.rpow_one]
          have ht12_ne : (t : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
          have hm12_ne : m ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
          rw [hpow]
          field_simp [ht_pos.ne', ht12_ne, hm12_ne]
          norm_num
  have h1mv : 0 < 1 - (1 + m ^ 2) * v ^ 2 := one_sub_one_add_sq_mul_sq_pos hv
  let f : ℝ → ℝ := fun u ↦ 1 - (1 + m ^ 2) * u ^ 2
  let g : ℝ → ℝ := fun u ↦ (f u) ^ (-(1 / 4 : ℝ))
  have hf_cont : ContinuousAt f v :=
    (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt
  have hg_cont : ContinuousAt g v :=
    (Real.continuousAt_rpow_const (f v) (-(1 / 4 : ℝ)) (Or.inl h1mv.ne')).comp hf_cont
  have hg_lim : Filter.Tendsto (fun t : ℕ ↦ g ((xSeq t : ℝ) / (t : ℝ)) - g v)
      Filter.atTop (nhds 0) := by
    simpa using ((hg_cont.tendsto.comp (hx.tendsto_div (by norm_num))).sub_const (g v))
  have herr2 : Filter.Tendsto (fun t : ℕ ↦
      Real.sqrt (2 * m / Real.pi) * (g ((xSeq t : ℝ) / (t : ℝ)) - g v) *
        Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (hg_lim.abs.const_mul (Real.sqrt (2 * m / Real.pi))))
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hsum := herr1.add herr2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hev_u] with t ht hu_t
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hdiff_pos : 0 < (t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2 := by
    have hlt : |(xSeq t : ℝ)| / (t : ℝ) < 1 / Real.sqrt (1 + m ^ 2) := by linarith
    have hs_pos : 0 < Real.sqrt (1 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hmul : |(xSeq t : ℝ)| * Real.sqrt (1 + m ^ 2) < (t : ℝ) := by
      have h := mul_lt_mul_of_pos_right hlt hs_pos
      rw [one_div_mul_cancel hs_pos.ne', div_mul_eq_mul_div, div_lt_one ht_pos] at h
      exact h
    have hsq : (|(xSeq t : ℝ)| * Real.sqrt (1 + m ^ 2)) ^ 2 < (t : ℝ) ^ 2 := by
      simpa only [sq] using mul_self_lt_mul_self (by positivity) hmul
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hamp_eq : (t : ℝ) ^ (1 / 2 : ℝ) *
      ((t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) =
      g ((xSeq t : ℝ) / (t : ℝ)) := by
    have hsplit : 1 - (1 + m ^ 2) * ((xSeq t : ℝ) / (t : ℝ)) ^ 2 =
        ((t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2) / (t : ℝ) ^ 2 := by
      field_simp [ht_pos.ne']
    have hT_rpow : ((t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) = (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_mul ht_pos.le]
      congr 1; norm_num
    have hT_cancel : (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
    dsimp [g, f]
    rw [hsplit, Real.div_rpow hdiff_pos.le (sq_nonneg _), hT_rpow]
    have hne : (t : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    calc (t : ℝ) ^ (1 / 2 : ℝ) * ((t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ))
        = (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
            (((t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) /
              (t : ℝ) ^ (-(1 / 2 : ℝ))) := by field_simp [hne]
      _ = ((t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) /
            (t : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hT_cancel, one_mul]
  calc (t : ℝ) ^ (1 / 2 : ℝ) * (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
          Real.sqrt (2 * m / Real.pi) *
            ((t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
            Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1)) +
        Real.sqrt (2 * m / Real.pi) * (g ((xSeq t : ℝ) / (t : ℝ)) - g v) *
          Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1)
      = (t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
          Real.sqrt (2 * m / Real.pi) *
            ((t : ℝ) ^ (1 / 2 : ℝ) *
              ((t : ℝ) ^ 2 - (1 + m ^ 2) * (xSeq t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ))) *
            Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1) +
          Real.sqrt (2 * m / Real.pi) * (g ((xSeq t : ℝ) / (t : ℝ)) - g v) *
            Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1) := by ring
    _ = (t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
          Real.sqrt (2 * m / Real.pi) * g v * Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1) := by
        rw [hamp_eq]; ring

/-- Explicit asymptotic bridge between `t^(1/2) * (ã_1(x_t, t, m, 1) - ã_1(x_t - 2T, t, m, 1))`
and `√(2m/π) * (1 - (1 + m²)v²)^(-1/4) * (sin θ(x_t, t, m, 1) - sin θ(x_t - 2T, t, m, 1))`
for `0 < m ≤ 1`, `v ∈ (-1/√(1+m²), 1/√(1+m²))`, `x_t = v t + o(t^(1/2))`, and eventually odd
`x_t + t` (§5, Lemma 2). -/
theorem tendsto_sqrt_mul_tildeA1_diff_sub_leading {m v : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)))
    (T : ℕ) {xSeq : ℕ → ℤ} (hx : IsDipSeq (1 / 2) v xSeq)
    (hodd : ∀ᶠ t : ℕ in Filter.atTop, Odd (xSeq t + (t : ℤ))) :
    Filter.Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ (1 / 2 : ℝ) *
          (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
            tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1) -
        Real.sqrt (2 * m / Real.pi) * (1 - (1 + m ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) *
          (Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1) -
            Real.sin (theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1)))
      Filter.atTop (nhds 0) := by
  have hx' : IsDipSeq (1 / 2) v (fun t ↦ xSeq t - 2 * (T : ℤ)) :=
    hx.sub_const (by norm_num) (2 * (T : ℤ))
  have hodd' : ∀ᶠ t : ℕ in Filter.atTop, Odd ((xSeq t - 2 * (T : ℤ)) + (t : ℤ)) := by
    filter_upwards [hodd] with t ht
    rcases ht with ⟨q, hq⟩
    exact ⟨q - (T : ℤ), by omega⟩
  have h1 := tendsto_sqrt_mul_tildeA1_sub_leading hm0 hm1 hv hx hodd
  have h2 := tendsto_sqrt_mul_tildeA1_sub_leading hm0 hm1 hv hx' hodd'
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  exact hsub.congr fun t ↦ by ring

/-! ### Section 5, Lemma 2 (`dips-gamma-lemma`) and parity counterexample -/

/-- **Lemma 2** (`\label{dips-gamma-lemma}`, parity-repaired): for `0 < m ≤ 1`,
`v ∈ (-1/√(1+m²), 1/√(1+m²))`, `T : ℕ`, and an integer sequence `x_t = v t + o(t^(1/2))` with
`x_t + t` eventually odd, `ã_1(x_t, t, m, 1) - ã_1(x_t - 2T, t, m, 1) = o(t^(-1/2))` holds if and
only if `γ_t(x_t) → 0`. -/
theorem satisfiesDipLim_iff_tendsto_gammaSeq_of_odd {m v : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)))
    (T : ℕ) {xSeq : ℕ → ℤ} (hx : IsDipSeq (1 / 2) v xSeq)
    (hodd : ∀ᶠ t : ℕ in Filter.atTop, Odd (xSeq t + (t : ℤ))) :
    SatisfiesDipLim (-1 / 2) m T xSeq ↔
      Filter.Tendsto (gammaSeq m T xSeq) Filter.atTop (nhds 0) := by
  rw [satisfiesDipLim_def, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    isLittleO_neg_half_iff_tendsto, ← tendsto_sin_theta_sub_zero_iff_gammaSeq m T xSeq]
  have hbridge := tendsto_sqrt_mul_tildeA1_diff_sub_leading hm0 hm1 hv T hx hodd
  set c : ℝ := Real.sqrt (2 * m / Real.pi) * (1 - (1 + m ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ))
  have hc_pos : 0 < c := by
    have h1mv : 0 < 1 - (1 + m ^ 2) * v ^ 2 := one_sub_one_add_sq_mul_sq_pos hv
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos h1mv _)
  constructor
  · intro hA
    have hscaled : Filter.Tendsto (fun t : ℕ ↦ c * (Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1) -
        Real.sin (theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1))) Filter.atTop (nhds 0) := by
      have hsub := hA.sub hbridge
      rw [sub_zero] at hsub
      exact hsub.congr fun t ↦ by dsimp [c]; ring
    have hdiv := hscaled.const_mul c⁻¹
    rw [mul_zero] at hdiv
    exact hdiv.congr fun t ↦ by
      dsimp [c]
      field_simp [hc_pos.ne']
      have hc1 : (1 - (1 + m ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos (one_sub_one_add_sq_mul_sq_pos hv) _).ne'
      have hc2 : Real.sqrt (2 * m / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hc1, hc2]
  · intro hsin
    have hadd := hbridge.add (hsin.const_mul c)
    rw [mul_zero, add_zero] at hadd
    exact hadd.congr fun t ↦ by dsimp [c]; ring

/-- Source erratum counterexample for §5, Lemma 2: without the
assumption that `x_t + t` is eventually odd, `SatisfiesDipLim (-1 / 2) m T xSeq` can hold
(trivially by `tildeA1_eps1_eq_zero_of_even_add`) while `γ_t(x_t)` fails to converge to `0`. -/
theorem not_satisfiesDipLim_iff_gammaSeq_without_parity :
    ∃ (m v : ℝ) (T : ℕ) (xSeq : ℕ → ℤ),
      0 < m ∧ m ≤ 1 ∧ 1 ≤ T ∧
        v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)) ∧
        IsDipSeq (1 / 2) v xSeq ∧
        SatisfiesDipLim (-1 / 2) m T xSeq ∧
        ¬ Filter.Tendsto (gammaSeq m T xSeq) Filter.atTop (nhds 0) := by
  have hv_mem : (1 / 2 : ℝ) ∈ Set.Ioo (-1 / Real.sqrt (1 + (1 : ℝ) ^ 2))
      (1 / Real.sqrt (1 + (1 : ℝ) ^ 2)) := by
    have hsqrt_lt : Real.sqrt (1 + (1 : ℝ) ^ 2) < 2 := by
      rw [show (1 + (1 : ℝ) ^ 2 : ℝ) = 2 by norm_num, Real.sqrt_lt' (by positivity)]
      norm_num
    have hsqrt_pos : 0 < Real.sqrt (1 + (1 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨?_, ?_⟩
    · have hneg : -1 / Real.sqrt (1 + (1 : ℝ) ^ 2) = -(1 / Real.sqrt (1 + (1 : ℝ) ^ 2)) :=
        neg_div _ _
      rw [hneg]
      linarith [div_pos one_pos hsqrt_pos]
    · rw [lt_div_iff₀ hsqrt_pos, one_div_mul_eq_div, div_lt_one (by norm_num : (0 : ℝ) < 2)]
      exact hsqrt_lt
  let ySeq : ℕ → ℤ := fun t ↦
    if (⌊(1 / 2 : ℝ) * (t : ℝ)⌋ + (t : ℤ)) % 2 = 0 then ⌊(1 / 2 : ℝ) * (t : ℝ)⌋
    else ⌊(1 / 2 : ℝ) * (t : ℝ)⌋ + 1
  let zSeq : ℕ → ℤ := fun t ↦ ySeq t + 2
  have hy_even : ∀ t : ℕ, Even (ySeq t + (t : ℤ)) := fun t ↦ by
    dsimp [ySeq]
    split_ifs with hmod <;> rw [Int.even_iff] <;> omega
  have hz_even : ∀ t : ℕ, Even (zSeq t + (t : ℤ)) := fun t ↦ by
    obtain ⟨q, hq⟩ := hy_even t
    exact ⟨q + 1, by dsimp [zSeq]; omega⟩
  have hy_dip : IsDipSeq (1 / 2) (1 / 2) ySeq := by
    rw [isDipSeq_iff]
    refine (Asymptotics.IsBigO.of_bound (1 : ℝ)
      (g := fun _ : ℕ ↦ (1 : ℝ)) (Eventually.of_forall fun t ↦ ?_)).trans_isLittleO
        (isLittleO_const_neg_half (C := 1))
    have hfl1 := Int.sub_one_lt_floor ((1 / 2 : ℝ) * (t : ℝ))
    have hfl2 := Int.floor_le ((1 / 2 : ℝ) * (t : ℝ))
    rw [Real.norm_eq_abs, norm_one, one_mul, abs_le]
    dsimp [ySeq]
    split_ifs <;> push_cast <;> exact ⟨by linarith, by linarith⟩
  have hz_dip : IsDipSeq (1 / 2) (1 / 2) zSeq := hy_dip.add_const (by norm_num) 2
  have hsat_of_even : ∀ xSeq : ℕ → ℤ, (∀ t : ℕ, Even (xSeq t + (t : ℤ))) →
      SatisfiesDipLim (-1 / 2) 1 1 xSeq := fun xSeq hev ↦ by
    rw [satisfiesDipLim_def]
    refine (Asymptotics.isLittleO_zero _ _).congr' (Eventually.of_forall fun t ↦ ?_)
      EventuallyEq.rfl
    have hev' : Even ((xSeq t - 2 * ((1 : ℕ) : ℤ)) + (t : ℤ)) := by
      obtain ⟨q, hq⟩ := hev t
      exact ⟨q - 1, by omega⟩
    dsimp only
    rw [tildeA1_eps1_eq_zero_of_even_add (hev t), tildeA1_eps1_eq_zero_of_even_add hev', sub_zero]
  have hy_sat := hsat_of_even ySeq hy_even
  have hz_sat := hsat_of_even zSeq hz_even
  have hdm_not : ∀ xSeq : ℕ → ℤ, IsDipSeq (1 / 2) (1 / 2) xSeq →
      ¬ Filter.Tendsto (fun t ↦ rhoDist (2 * Real.pi) 0 (deltaMinus 1 1 xSeq t))
        Filter.atTop (nhds 0) := by
    intro xSeq hx
    rw [← tendstoMod_iff_rhoDist_tendsto_zero (by positivity),
      tendstoMod_deltaMinus_zero_iff zero_lt_one hv_mem one_pos hx]
    rintro ⟨k, hk1, hk2, hk_eq⟩
    have hk_zero : k = 0 := by
      have hk1' : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast at hk1 ⊢; linarith
      have hk2' : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at hk2 ⊢; linarith
      have hk1_z : (-1 : ℤ) < k := Int.cast_lt.mp hk1'
      have hk2_z : k < 1 := Int.cast_lt.mp hk2'
      omega
    have h0 : (1 / 2 : ℝ) = 0 := by
      rw [hk_eq, hk_zero, dipVelocityFormula_def]
      simp
    norm_num at h0
  by_contra hnot
  push Not at hnot
  have hy_gam : Filter.Tendsto (gammaSeq 1 1 ySeq) Filter.atTop (nhds 0) :=
    hnot 1 (1 / 2) 1 ySeq zero_lt_one le_rfl le_rfl hv_mem hy_dip hy_sat
  have hz_gam : Filter.Tendsto (gammaSeq 1 1 zSeq) Filter.atTop (nhds 0) :=
    hnot 1 (1 / 2) 1 zSeq zero_lt_one le_rfl le_rfl hv_mem hz_dip hz_sat
  have hdp_of_gam : ∀ xSeq : ℕ → ℤ, IsDipSeq (1 / 2) (1 / 2) xSeq →
      Filter.Tendsto (gammaSeq 1 1 xSeq) Filter.atTop (nhds 0) →
      TendstoMod (2 * Real.pi) (deltaPlus 1 1 xSeq) Real.pi := by
    intro xSeq hx hgam
    have hdm_lim := tendsto_deltaMinus zero_lt_one hv_mem 1 hx
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let L : ℝ := -2 * (1 : ℕ) * Real.arcsin ((1 : ℝ) * (1 / 2) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))
    have hrho_lim : Filter.Tendsto (fun t ↦ rhoDist (2 * Real.pi) 0 (deltaMinus 1 1 xSeq t))
        Filter.atTop (nhds (rhoDist (2 * Real.pi) 0 L)) := by
      simp_rw [rhoDist_eq_dist_addCircle (2 * Real.pi)]
      exact tendsto_const_nhds.dist (continuous_quotient_mk'.continuousAt.tendsto.comp hdm_lim)
    have hrho_pos : 0 < rhoDist (2 * Real.pi) 0 L := by
      rcases eq_or_lt_of_le (rhoDist_nonneg (2 * Real.pi) 0 L) with h0 | hpos
      · exfalso
        exact hdm_not xSeq hx (by simpa [← h0] using hrho_lim)
      · exact hpos
    have hev_lt : ∀ᶠ t : ℕ in Filter.atTop,
        gammaSeq 1 1 xSeq t < rhoDist (2 * Real.pi) 0 (deltaMinus 1 1 xSeq t) := by
      filter_upwards [hgam.eventually (Iio_mem_nhds (half_pos hrho_pos)),
        hrho_lim.eventually (Ioi_mem_nhds (half_lt_self hrho_pos))] with t h1 h2
      linarith
    rw [tendstoMod_iff_rhoDist_tendsto_zero (by positivity)]
    refine hgam.congr' ?_
    filter_upwards [hev_lt] with t ht
    rw [gammaSeq_def] at ht ⊢
    rcases le_total (rhoDist (2 * Real.pi) 0 (deltaMinus 1 1 xSeq t))
        (rhoDist (2 * Real.pi) Real.pi (deltaPlus 1 1 xSeq t)) with hle | hle
    · exfalso; rw [min_eq_left hle] at ht; exact lt_irrefl _ ht
    · exact min_eq_right hle
  have hdp_diff : TendstoMod (2 * Real.pi)
      (fun t ↦ deltaPlus 1 1 ySeq t - deltaPlus 1 1 zSeq t) 0 := by
    simpa using (hdp_of_gam ySeq hy_dip hy_gam).sub (hdp_of_gam zSeq hz_dip hz_gam)
  have hdiff_lim : Filter.Tendsto (fun t ↦ deltaPlus 1 1 ySeq t - deltaPlus 1 1 zSeq t)
      Filter.atTop
      (nhds (4 * Real.arcsin ((1 : ℝ) * (1 / 2) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)))) := by
    have hlim := ((tendsto_deltaPlus_sub_linear zero_lt_one hv_mem 1 hy_dip).sub
      (tendsto_deltaPlus_sub_linear zero_lt_one hv_mem 1 hz_dip)).add
      (tendsto_const_nhds
        (x := 4 * Real.arcsin ((1 : ℝ) * (1 / 2) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))))
    rw [sub_self, zero_add] at hlim
    exact hlim.congr fun t ↦ by dsimp [zSeq]; push_cast; ring
  have harcsin_val : (1 : ℝ) * (1 / 2) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = 1 / Real.sqrt 3 := by
    have h3 : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
    rw [one_mul, h3, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
    ring
  rw [harcsin_val] at hdiff_lim
  have hmod_iff := tendstoMod_iff_rhoDist_tendsto_zero (by positivity : 0 < 2 * Real.pi)
    (u := fun t ↦ deltaPlus 1 1 ySeq t - deltaPlus 1 1 zSeq t) (c := 0)
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hrho0 : rhoDist (2 * Real.pi) 0 (4 * Real.arcsin (1 / Real.sqrt 3)) = 0 := by
    have hcont : Filter.Tendsto (fun t ↦ rhoDist (2 * Real.pi) 0
        (deltaPlus 1 1 ySeq t - deltaPlus 1 1 zSeq t)) Filter.atTop
        (nhds (rhoDist (2 * Real.pi) 0 (4 * Real.arcsin (1 / Real.sqrt 3)))) := by
      simp_rw [rhoDist_eq_dist_addCircle (2 * Real.pi)]
      exact tendsto_const_nhds.dist (continuous_quotient_mk'.continuousAt.tendsto.comp hdiff_lim)
    exact tendsto_nhds_unique hcont (hmod_iff.mp hdp_diff)
  rw [rhoDist_eq_dist_addCircle (2 * Real.pi), dist_comm, QuotientAddGroup.mk_zero,
    dist_zero_right, AddCircle.norm_eq, abs_eq_zero, sub_eq_zero] at hrho0
  set k : ℤ := round ((2 * Real.pi)⁻¹ * (4 * Real.arcsin (1 / Real.sqrt 3)))
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have harc_pos : 0 < Real.arcsin (1 / Real.sqrt 3) :=
    Real.arcsin_pos.mpr (div_pos one_pos hs3_pos)
  have h1_lt_s2 : 1 / Real.sqrt 3 < Real.sqrt 2 / 2 := by
    have heq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      rw [div_eq_div_iff (by norm_num) hs2_pos.ne', one_mul, ← sq, Real.sq_sqrt (by norm_num)]
    rw [heq]
    exact one_div_lt_one_div_of_lt hs2_pos (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have harc_lt_pi4 : Real.arcsin (1 / Real.sqrt 3) < Real.pi / 4 := by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4)
      (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 2), Real.sin_pi_div_four]
    have hsqrt2_le2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hlow : -1 ≤ 1 / Real.sqrt 3 := by linarith [div_nonneg zero_le_one hs3_pos.le]
    exact Real.arcsin_lt_arcsin hlow h1_lt_s2 (by linarith)
  have h4_lt_pi : 4 * Real.arcsin (1 / Real.sqrt 3) < Real.pi := by linarith
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hk_eq_div : 4 * Real.arcsin (1 / Real.sqrt 3) / (2 * Real.pi) = (k : ℝ) := by
    rw [hrho0]
    field_simp [hpi_ne]
  have hval_pos : 0 < 4 * Real.arcsin (1 / Real.sqrt 3) / (2 * Real.pi) := by positivity
  have hval_lt_one : 4 * Real.arcsin (1 / Real.sqrt 3) / (2 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [Real.pi_pos]
  rw [hk_eq_div] at hval_pos hval_lt_one
  have hk_gt : ((0 : ℤ) : ℝ) < (k : ℝ) := by simpa using hval_pos
  have hk_lt : (k : ℝ) < ((1 : ℤ) : ℝ) := by simpa using hval_lt_one
  have hk1_z : 0 < k := Int.cast_lt.mp hk_gt
  have hk2_z : k < 1 := Int.cast_lt.mp hk_lt
  omega

/-! ### Section 5, Theorem 5 (`dips-a1-theorem`) -/

/-- **Theorem 5** (`\label{dips-a1-theorem}`, `ε = 1` specialization): for `0 < m ≤ 1` and
`1 ≤ T`, the dips of order `T` of `ã_1(x, t, m, 1)` with width exponent `1 / 2` and depth exponent
`-1 / 2` are exactly `dipVelocityFormula m 1 T k` for `k ∈ ℤ ∩ (-T/2, T/2)`. -/
theorem isDipEps1_iff {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {T : ℕ} (hT : 1 ≤ T) (v : ℝ) :
    IsDipEps1 (1 / 2) (-1 / 2) m T v ↔
      ∃ k : ℤ, -(T : ℝ) / 2 < (k : ℝ) ∧ (k : ℝ) < (T : ℝ) / 2 ∧
        v = dipVelocityFormula m 1 T k := by
  rw [isDipEps1_def]
  constructor
  · rintro ⟨_, hv_mem, hforall⟩
    by_contra hnot
    obtain ⟨xSeq, hx_odd, hx_dip, hdp_not⟩ :=
      exists_odd_isDipSeq_not_tendstoMod_deltaPlus T hm0 hv_mem Real.pi
    have hsat := hforall xSeq hx_dip
    have hgam := (satisfiesDipLim_iff_tendsto_gammaSeq_of_odd hm0 hm1 hv_mem T hx_dip
      (Eventually.of_forall hx_odd)).mp hsat
    have hdm_not : ¬ TendstoMod (2 * Real.pi) (deltaMinus m T xSeq) 0 := by
      rw [tendstoMod_deltaMinus_zero_iff hm0 hv_mem hT hx_dip]
      exact hnot
    have hdm_lim := tendsto_deltaMinus hm0 hv_mem T hx_dip
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let L : ℝ := -2 * (T : ℝ) * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2))
    have hrho_lim : Filter.Tendsto (fun t ↦ rhoDist (2 * Real.pi) 0 (deltaMinus m T xSeq t))
        Filter.atTop (nhds (rhoDist (2 * Real.pi) 0 L)) := by
      simp_rw [rhoDist_eq_dist_addCircle (2 * Real.pi)]
      exact tendsto_const_nhds.dist (continuous_quotient_mk'.continuousAt.tendsto.comp hdm_lim)
    have hrho_pos : 0 < rhoDist (2 * Real.pi) 0 L := by
      rcases eq_or_lt_of_le (rhoDist_nonneg (2 * Real.pi) 0 L) with h0 | hpos
      · exfalso
        exact hdm_not ((tendstoMod_iff_rhoDist_tendsto_zero (by positivity)).mpr
          (by simpa [← h0] using hrho_lim))
      · exact hpos
    have hev_lt : ∀ᶠ t : ℕ in Filter.atTop,
        gammaSeq m T xSeq t < rhoDist (2 * Real.pi) 0 (deltaMinus m T xSeq t) := by
      filter_upwards [hgam.eventually (Iio_mem_nhds (half_pos hrho_pos)),
        hrho_lim.eventually (Ioi_mem_nhds (half_lt_self hrho_pos))] with t h1 h2
      linarith
    apply hdp_not
    rw [tendstoMod_iff_rhoDist_tendsto_zero (by positivity)]
    refine hgam.congr' ?_
    filter_upwards [hev_lt] with t ht
    rw [gammaSeq_def] at ht ⊢
    rcases le_total (rhoDist (2 * Real.pi) 0 (deltaMinus m T xSeq t))
        (rhoDist (2 * Real.pi) Real.pi (deltaPlus m T xSeq t)) with hle | hle
    · exfalso; rw [min_eq_left hle] at ht; exact lt_irrefl _ ht
    · exact min_eq_right hle
  · rintro ⟨k, hk1, hk2, rfl⟩
    have hv_mem : dipVelocityFormula m 1 T k ∈
        Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)) := by
      simpa using dipVelocityFormula_mem_Ioo hm0 zero_lt_one hT hk1 hk2
    refine ⟨hT, hv_mem, fun xSeq hx ↦ ?_⟩
    let ySeq : ℕ → ℤ := fun t ↦ if Odd (xSeq t + (t : ℤ)) then xSeq t else xSeq t + 1
    have hy_odd : ∀ t : ℕ, Odd (ySeq t + (t : ℤ)) := fun t ↦ by
      dsimp [ySeq]
      split_ifs with h
      · exact h
      · rw [Int.not_odd_iff_even] at h
        obtain ⟨q, hq⟩ := h
        exact ⟨q, by omega⟩
    have hy_dip : IsDipSeq (1 / 2) (dipVelocityFormula m 1 T k) ySeq := by
      have hdiff : (fun t : ℕ ↦ (ySeq t : ℝ) - (xSeq t : ℝ)) =o[Filter.atTop]
          (fun t : ℕ ↦ (t : ℝ) ^ (1 / 2 : ℝ)) := by
        refine (Asymptotics.IsBigO.of_bound (1 : ℝ)
          (g := fun _ : ℕ ↦ (1 : ℝ)) (Eventually.of_forall fun t ↦ ?_)).trans_isLittleO
            (isLittleO_const_neg_half (C := 1))
        rw [Real.norm_eq_abs, norm_one, one_mul]
        dsimp [ySeq]
        split_ifs <;> simp
      rw [isDipSeq_iff] at hx ⊢
      exact (hx.add hdiff).congr' (Eventually.of_forall fun t ↦ by ring) EventuallyEq.rfl
    have hy_dm : TendstoMod (2 * Real.pi) (deltaMinus m T ySeq) 0 :=
      (tendstoMod_deltaMinus_zero_iff hm0 hv_mem hT hy_dip).mpr ⟨k, hk1, hk2, rfl⟩
    have hy_gam : Filter.Tendsto (gammaSeq m T ySeq) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun t ↦ ?_) (fun t ↦ ?_)
        ((tendstoMod_iff_rhoDist_tendsto_zero (by positivity)).mp hy_dm)
      · rw [gammaSeq_def]
        exact le_min (rhoDist_nonneg _ _ _) (rhoDist_nonneg _ _ _)
      · rw [gammaSeq_def]
        exact min_le_left _ _
    have hy_sat := (satisfiesDipLim_iff_tendsto_gammaSeq_of_odd hm0 hm1 hv_mem T hy_dip
      (Eventually.of_forall hy_odd)).mpr hy_gam
    rw [satisfiesDipLim_def] at hy_sat ⊢
    refine (Asymptotics.IsBigO.of_bound (1 : ℝ) (Eventually.of_forall fun t ↦ ?_)).trans_isLittleO
      hy_sat
    rw [one_mul]
    by_cases hodd_t : Odd (xSeq t + (t : ℤ))
    · dsimp only [ySeq]
      split_ifs
      exact le_rfl
    · rw [Int.not_odd_iff_even] at hodd_t
      have hev' : Even ((xSeq t - 2 * (T : ℤ)) + (t : ℤ)) := by
        obtain ⟨q, hq⟩ := hodd_t
        exact ⟨q - (T : ℤ), by omega⟩
      rw [tildeA1_eps1_eq_zero_of_even_add hodd_t, tildeA1_eps1_eq_zero_of_even_add hev', sub_zero,
        norm_zero]
      exact norm_nonneg _

/-- **Theorem 5**: for `0 < m`, `0 < ε ≤ 1 / m`, and `1 ≤ T`, the
dips of order `T` of `ã_1(x, t, m, ε)` with width exponent `1 / 2` and depth exponent `-1 / 2`
are exactly `dipVelocityFormula m ε T k` for `k ∈ ℤ ∩ (-T/2, T/2)`. -/
theorem isDip_iff {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (hεm : ε ≤ 1 / m) {T : ℕ} (hT : 1 ≤ T)
    (v : ℝ) :
    IsDip (1 / 2) (-1 / 2) m ε T v ↔
      ∃ k : ℤ, -(T : ℝ) / 2 < (k : ℝ) ∧ (k : ℝ) < (T : ℝ) / 2 ∧
        v = dipVelocityFormula m ε T k := by
  have hmε0 : 0 < m * ε := mul_pos hm hε
  have hmε1 : m * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left hεm hm.le).trans_eq (mul_one_div_cancel hm.ne')
  rw [isDip_def, isDipEps1_iff hmε0 hmε1 hT v]
  simp only [dipVelocityFormula_eps_scaling]

/-! ### Section 5, Proposition 5 (`lowerbound-sharpness-proposition`) & Section 1, Remark 1 -/

/-- Stronger sharpness theorem for `ε = 1` (§5, Proposition 5): for `0 < m ≤ 1`,
`v₀ < 1 / √(1 + m²)`, and every `N : ℕ`, there exist `x : ℤ` and `t ≥ N` with `Odd (x + t)`,
`v₀ ≤ x / t < 1 / √(1 + m²)`, `tildeA1 x t m 1 ≠ 0`, and
`Real.sign (tildeA1 x t m 1) ≠ (-1) ^ ((t - x - 1).toNat / 2)`. -/
theorem exists_nonzero_sign_ne_below_peak_eps1 {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (v₀ : ℝ) (hv₀ : v₀ < 1 / Real.sqrt (1 + m ^ 2)) :
    ∀ N : ℕ, ∃ (x : ℤ) (t : ℕ), N ≤ t ∧ Odd (x + (t : ℤ)) ∧
      v₀ ≤ (x : ℝ) / (t : ℝ) ∧ (x : ℝ) / (t : ℝ) < 1 / Real.sqrt (1 + m ^ 2) ∧
      tildeA1 (x : ℝ) (t : ℝ) m 1 ≠ 0 ∧
      Real.sign (tildeA1 (x : ℝ) (t : ℝ) m 1) ≠ (-1 : ℝ) ^ (((t : ℤ) - x - 1).toNat / 2) := by
  intro N
  obtain ⟨T, k, hT_odd, hT1, hk1, hk2, hv_gt, hv_lt⟩ := exists_odd_dipVelocityFormula_gt hm0 hv₀
  set v : ℝ := dipVelocityFormula m 1 T k
  have hv_mem : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)) :=
    ⟨(max_lt_iff.mp hv_gt).2, hv_lt⟩
  have hv0_lt : v₀ < v := (max_lt_iff.mp hv_gt).1
  obtain ⟨xSeq, hx_odd, hx_dip, hdp_not⟩ :=
    exists_odd_isDipSeq_not_tendstoMod_deltaPlus T hm0 hv_mem 0
  have hdm_mod : TendstoMod (2 * Real.pi) (deltaMinus m T xSeq) 0 :=
    (tendstoMod_deltaMinus_zero_iff hm0 hv_mem hT1 hx_dip).mpr ⟨k, hk1, hk2, rfl⟩
  have h2theta_not : ¬ TendstoMod (2 * Real.pi)
      (fun t ↦ 2 * theta (xSeq t : ℝ) (t : ℝ) m 1) 0 := by
    intro h2t
    apply hdp_not
    have hsub := h2t.sub hdm_mod
    rw [sub_zero] at hsub
    have heq_fn : (fun t ↦ 2 * theta (xSeq t : ℝ) (t : ℝ) m 1 - deltaMinus m T xSeq t) =
        deltaPlus m T xSeq := by
      ext t
      rw [deltaPlus_def, deltaMinus_def]
      ring
    rwa [heq_fn] at hsub
  have hsin_not : ¬ Filter.Tendsto
      (fun t : ℕ ↦ Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1)) Filter.atTop (nhds 0) := by
    intro hsin
    apply h2theta_not
    rw [tendstoMod_iff_rhoDist_tendsto_zero (by positivity)]
    refine squeeze_zero (fun _ ↦ rhoDist_nonneg _ _ _) (fun t ↦ ?_)
      (by simpa using hsin.abs.const_mul Real.pi)
    have hb := (abs_sin_half_bounds (2 * theta (xSeq t : ℝ) (t : ℝ) m 1)).1
    rw [show 2 * theta (xSeq t : ℝ) (t : ℝ) m 1 / 2 = theta (xSeq t : ℝ) (t : ℝ) m 1 by ring] at hb
    rw [mul_comm Real.pi]
    exact (div_le_iff₀ Real.pi_pos).mp hb
  rw [Metric.tendsto_atTop] at hsin_not
  push Not at hsin_not
  obtain ⟨η, hη, hη_freq⟩ := hsin_not
  have hdip_v : IsDipEps1 (1 / 2) (-1 / 2) m T v :=
    (isDipEps1_iff hm0 hm1 hT1 v).mpr ⟨k, hk1, hk2, rfl⟩
  have hsat : SatisfiesDipLim (-1 / 2) m T xSeq :=
    (isDipEps1_def _ _ _ _ _).mp hdip_v |>.2.2 xSeq hx_dip
  have hdiff_lim : Filter.Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ (1 / 2 : ℝ) * (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
        tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1)) Filter.atTop (nhds 0) := by
    have hsat' : SatisfiesDipLim (-(1 / 2 : ℝ)) m T xSeq := by
      simpa only [neg_div] using hsat
    exact isLittleO_neg_half_iff_tendsto.mp ((satisfiesDipLim_def _ _ _ _).mp hsat')
  have hlead_lim := tendsto_sqrt_mul_tildeA1_sub_leading hm0 hm1 hv_mem hx_dip
    (Eventually.of_forall hx_odd)
  set c : ℝ := Real.sqrt (2 * m / Real.pi) * (1 - (1 + m ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ))
  have hc_pos : 0 < c := by
    have h1mv : 0 < 1 - (1 + m ^ 2) * v ^ 2 := one_sub_one_add_sq_mul_sq_pos hv_mem
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos h1mv _)
  have hx'_dip : IsDipSeq (1 / 2) v (fun t ↦ xSeq t - 2 * (T : ℤ)) :=
    hx_dip.sub_const (by norm_num) (2 * (T : ℤ))
  have hev_t : ∀ᶠ t : ℕ in Filter.atTop,
      N ≤ t ∧
      1 ≤ t ∧
      v₀ ≤ (xSeq t : ℝ) / (t : ℝ) ∧
      (xSeq t : ℝ) / (t : ℝ) < 1 / Real.sqrt (1 + m ^ 2) ∧
      v₀ ≤ ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) / (t : ℝ) ∧
      ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) / (t : ℝ) < 1 / Real.sqrt (1 + m ^ 2) ∧
      |(t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
        c * Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1)| < c * η / 4 ∧
      |(t : ℝ) ^ (1 / 2 : ℝ) * (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
        tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1)| < c * η / 4 := by
    have hIoo : Set.Ioo v₀ (1 / Real.sqrt (1 + m ^ 2)) ∈ nhds v :=
      isOpen_Ioo.mem_nhds ⟨hv0_lt, hv_lt⟩
    filter_upwards [eventually_ge_atTop (max N 1),
      (hx_dip.tendsto_div (by norm_num)).eventually hIoo,
      (hx'_dip.tendsto_div (by norm_num)).eventually hIoo,
      hlead_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < c * η / 4)),
      hdiff_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < c * η / 4))] with
      t ht h1 h2 h3 h4
    rw [Real.dist_eq, sub_zero] at h3 h4
    exact ⟨le_trans (le_max_left _ _) ht, le_trans (le_max_right _ _) ht,
      h1.1.le, h1.2, h2.1.le, h2.2, h3, h4⟩
  obtain ⟨M, hM⟩ := hev_t.exists_forall_of_atTop
  obtain ⟨t, htM, ht_sin⟩ := hη_freq M
  obtain ⟨htN, ht1, hv1_lo, hv1_hi, hv2_lo, hv2_hi, hlead_err, hdiff_err⟩ := hM t htM
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have ht12_pos : 0 < (t : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  rw [Real.dist_eq, sub_zero] at ht_sin
  have ha1_big : c * η * 3 / 4 < |(t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1| := by
    have htri : c * η ≤ c * |Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1)| :=
      mul_le_mul_of_nonneg_left ht_sin hc_pos.le
    have htri2 := abs_sub_abs_le_abs_sub
      (c * Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1))
      ((t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1)
    rw [abs_mul, abs_of_pos hc_pos] at htri2
    rw [abs_sub_comm] at hlead_err
    linarith
  have ha2_big : c * η / 2 <
      |(t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1| := by
    have htri := abs_sub_abs_le_abs_sub
      ((t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1)
      ((t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1)
    rw [← mul_sub] at htri
    linarith
  have ha1_ne : tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, abs_zero] at ha1_big
    linarith [mul_pos hc_pos hη]
  have ha2_ne : tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, abs_zero] at ha2_big
    linarith [mul_pos hc_pos hη]
  have hsame_sign : Real.sign (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1) =
      Real.sign (tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1) := by
    have hprod_pos : 0 < tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 *
        tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1 := by
      have hmul_pos : 0 < ((t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1) *
          ((t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1) := by
        set A := (t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1
        set B := (t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1
        have hAB : |A - B| < |A| := by
          have h1 : |A - B| < c * η / 4 := by simpa [A, B, mul_sub] using hdiff_err
          linarith [mul_pos hc_pos hη]
        by_contra hle
        push Not at hle
        have habs : |A - B| = |A| + |B| := by
          rcases lt_trichotomy A 0 with hA0 | hA0 | hA0
          · have hB0 : 0 ≤ B := nonneg_of_mul_nonpos_right hle hA0
            have hAB0 : A - B ≤ 0 := by linarith
            rw [abs_of_nonpos hAB0, abs_of_neg hA0, abs_of_nonneg hB0]; ring
          · rw [hA0, abs_zero] at ha1_big
            linarith [mul_pos hc_pos hη]
          · have hB0 : B ≤ 0 := nonpos_of_mul_nonpos_right hle hA0
            have hAB0 : 0 ≤ A - B := by linarith
            rw [abs_of_nonneg hAB0, abs_of_pos hA0, abs_of_nonpos hB0]; ring
        linarith [abs_nonneg B]
      have hsq_pos : 0 < (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 2 : ℝ) := mul_pos ht12_pos ht12_pos
      have heq : ((t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 (xSeq t : ℝ) (t : ℝ) m 1) *
            ((t : ℝ) ^ (1 / 2 : ℝ) * tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1) =
          ((t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 2 : ℝ)) *
            (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 *
              tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1) := by ring
      rw [heq] at hmul_pos
      exact pos_of_mul_pos_right hmul_pos hsq_pos.le
    rcases lt_trichotomy (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1) 0 with h1 | h1 | h1
    · have h2 : tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1 < 0 :=
        neg_of_mul_pos_right hprod_pos h1.le
      rw [Real.sign_of_neg h1, Real.sign_of_neg h2]
    · exact absurd h1 ha1_ne
    · have h2 : 0 < tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1 :=
        pos_of_mul_pos_right hprod_pos h1.le
      rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
  have hlt_t1 : xSeq t < (t : ℤ) := by
    have hs_ge : 1 ≤ Real.sqrt (1 + m ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg m])
    have hv1_lt1 : (xSeq t : ℝ) / (t : ℝ) < 1 :=
      hv1_hi.trans_le ((div_le_one (by positivity)).mpr hs_ge)
    exact_mod_cast (div_lt_one ht_pos).mp hv1_lt1
  have hodd2 : Odd ((xSeq t - 2 * (T : ℤ)) + (t : ℤ)) := by
    obtain ⟨q, hq⟩ := hx_odd t
    exact ⟨q - (T : ℤ), by omega⟩
  have hexp_step : ((t : ℤ) - (xSeq t - 2 * (T : ℤ)) - 1).toNat / 2 =
      ((t : ℤ) - xSeq t - 1).toNat / 2 + T := by
    obtain ⟨q, hq⟩ := hx_odd t
    omega
  have hopp : (-1 : ℝ) ^ (((t : ℤ) - (xSeq t - 2 * (T : ℤ)) - 1).toNat / 2) =
      -((-1 : ℝ) ^ (((t : ℤ) - xSeq t - 1).toNat / 2)) := by
    rw [hexp_step, pow_add, hT_odd.neg_one_pow, mul_neg_one]
  by_cases hneq : Real.sign (tildeA1 (xSeq t : ℝ) (t : ℝ) m 1) ≠
      (-1 : ℝ) ^ (((t : ℤ) - xSeq t - 1).toNat / 2)
  · exact ⟨xSeq t, t, htN, hx_odd t, hv1_lo, hv1_hi, ha1_ne, hneq⟩
  · push Not at hneq
    refine ⟨xSeq t - 2 * (T : ℤ), t, htN, hodd2, hv2_lo, hv2_hi, ha2_ne, ?_⟩
    rw [← hsame_sign, hneq, hopp]
    have hne : (-1 : ℝ) ^ (((t : ℤ) - xSeq t - 1).toNat / 2) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    exact fun h ↦ hne (by linarith)

/-- **Proposition 5** (`\label{lowerbound-sharpness-proposition}`, `ε = 1` specialization):
for `0 < m ≤ 1`, `v₀ < 1 / √(1 + m²)`, and every `N : ℕ`, there exist `x : ℤ` and `t ≥ N` with
`Odd (x + t)`, `v₀ ≤ x / t < 1 / √(1 + m²)`, and
`Real.sign (tildeA1 x t m 1) ≠ (-1) ^ ((t - x - 1).toNat / 2)`. -/
theorem exists_sign_ne_below_peak_eps1 {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (v₀ : ℝ) (hv₀ : v₀ < 1 / Real.sqrt (1 + m ^ 2)) :
    ∀ N : ℕ, ∃ (x : ℤ) (t : ℕ), N ≤ t ∧ Odd (x + (t : ℤ)) ∧
      v₀ ≤ (x : ℝ) / (t : ℝ) ∧ (x : ℝ) / (t : ℝ) < 1 / Real.sqrt (1 + m ^ 2) ∧
      Real.sign (tildeA1 (x : ℝ) (t : ℝ) m 1) ≠ (-1 : ℝ) ^ (((t : ℤ) - x - 1).toNat / 2) := by
  intro N
  obtain ⟨x, t, htN, hodd, hlo, hhi, _, hne⟩ :=
    exists_nonzero_sign_ne_below_peak_eps1 hm0 hm1 v₀ hv₀ N
  exact ⟨x, t, htN, hodd, hlo, hhi, hne⟩

/-- **Proposition 5** (`\label{lowerbound-sharpness-proposition}`, integer-coordinate scaled form):
for `0 < m`, `0 < ε ≤ 1 / m`, and `v₀ < 1 / √(1 + m² ε²)`, there exists `(nx, nt) ∈ ℤ²` with
`0 < nt`, `Odd (nx + nt)`, `v₀ ≤ (nx * ε) / (nt * ε) < 1 / √(1 + m² ε²)`, and
`Real.sign (tildeA1 (nx * ε) (nt * ε) m ε) ≠ (-1) ^ ((nt - nx - 1).toNat / 2)`. -/
theorem exists_sign_ne_below_peak {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (hεm : ε ≤ 1 / m)
    (v₀ : ℝ) (hv₀ : v₀ < 1 / Real.sqrt (1 + m ^ 2 * ε ^ 2)) :
    ∃ nx nt : ℤ, 0 < nt ∧ Odd (nx + nt) ∧
      v₀ ≤ ((nx : ℝ) * ε) / ((nt : ℝ) * ε) ∧
      ((nx : ℝ) * ε) / ((nt : ℝ) * ε) < 1 / Real.sqrt (1 + m ^ 2 * ε ^ 2) ∧
      Real.sign (tildeA1 ((nx : ℝ) * ε) ((nt : ℝ) * ε) m ε) ≠
        (-1 : ℝ) ^ ((nt - nx - 1).toNat / 2) := by
  have hmε0 : 0 < m * ε := mul_pos hm hε
  have hmε1 : m * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left hεm hm.le).trans_eq (mul_one_div_cancel hm.ne')
  have hv₀' : v₀ < 1 / Real.sqrt (1 + (m * ε) ^ 2) := by
    simpa [mul_pow] using hv₀
  obtain ⟨nx, nt, hnt1, hodd, hlo, hhi, hne⟩ :=
    exists_sign_ne_below_peak_eps1 hmε0 hmε1 v₀ hv₀' 1
  refine ⟨nx, (nt : ℤ), by omega, hodd, ?_, ?_, ?_⟩
  · rwa [mul_div_mul_right _ _ hε.ne']
  · rw [mul_div_mul_right _ _ hε.ne', show 1 + m ^ 2 * ε ^ 2 = 1 + (m * ε) ^ 2 by ring]
    exact hhi
  · rwa [tildeA1_eps_scaling hε, mul_div_cancel_right₀ _ hε.ne', mul_div_cancel_right₀ _ hε.ne']

/-- **Proposition 5** (`\label{lowerbound-sharpness-proposition}`, lattice-point form):
for `0 < m`, `0 < ε ≤ 1 / m`, and `v₀ < 1 / √(1 + m² ε²)`, there exists `(x, t) ∈ ε ℤ²` with
`0 < t`, `(x + t) / ε` an odd integer, `v₀ ≤ x / t < 1 / √(1 + m² ε²)`, and
`Real.sign (tildeA1 x t m ε) ≠ (-1) ^ (⌊(t - x - ε) / (2 * ε)⌋.toNat)`. -/
theorem exists_sign_ne_below_peak_lattice {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (hεm : ε ≤ 1 / m)
    (v₀ : ℝ) (hv₀ : v₀ < 1 / Real.sqrt (1 + m ^ 2 * ε ^ 2)) :
    ∃ x t : ℝ, InLattice ε (x, t) ∧ 0 < t ∧ (∃ k : ℤ, (x + t) / ε = 2 * k + 1) ∧
      v₀ ≤ x / t ∧ x / t < 1 / Real.sqrt (1 + m ^ 2 * ε ^ 2) ∧
      Real.sign (tildeA1 x t m ε) ≠ (-1 : ℝ) ^ (⌊(t - x - ε) / (2 * ε)⌋.toNat) := by
  obtain ⟨nx, nt, hnt_pos, hodd, hlo, hhi, hne⟩ :=
    exists_sign_ne_below_peak hm hε hεm v₀ hv₀
  refine ⟨(nx : ℝ) * ε, (nt : ℝ) * ε, (inLattice_iff_exists_mul hε.ne').mpr ⟨nx, nt, rfl⟩,
    mul_pos (Int.cast_pos.mpr hnt_pos) hε, ?_, hlo, hhi, ?_⟩
  · obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    rw [show ((nx : ℝ) * ε + (nt : ℝ) * ε) / ε = ((nx + nt : ℤ) : ℝ) by
      push_cast; field_simp [hε.ne'], hk]
    push_cast; ring
  · have hdiv_eq : ((nt : ℝ) * ε - (nx : ℝ) * ε - ε) / (2 * ε) =
        (((nt - nx - 1 : ℤ) : ℝ)) / 2 := by
      push_cast; field_simp [hε.ne']
    have hlt_nt : nx < nt := by
      have hs1 : 1 ≤ Real.sqrt (1 + m ^ 2 * ε ^ 2) := by
        apply Real.one_le_sqrt.mpr
        nlinarith [sq_nonneg m, sq_nonneg ε]
      have h1 : ((nx : ℝ) * ε) / ((nt : ℝ) * ε) < 1 :=
        hhi.trans_le ((div_le_one (by positivity)).mpr hs1)
      have ht_pos_r : 0 < (nt : ℝ) * ε := mul_pos (Int.cast_pos.mpr hnt_pos) hε
      have hmul : (nx : ℝ) * ε < (nt : ℝ) * ε := (div_lt_one ht_pos_r).mp h1
      exact Int.cast_lt.mp (lt_of_mul_lt_mul_right hmul hε.le)
    obtain ⟨k, hk⟩ := hodd
    have hev : nt - nx - 1 = 2 * (k - nx) := by omega
    have hfl : ⌊((nt : ℝ) * ε - (nx : ℝ) * ε - ε) / (2 * ε)⌋ = k - nx := by
      rw [hdiv_eq, hev]
      push_cast
      rw [show (2 * ((k : ℝ) - (nx : ℝ))) / 2 = ((k - nx : ℤ) : ℝ) by push_cast; ring,
        Int.floor_intCast]
    have htoNat : (k - nx).toNat = (nt - nx - 1).toNat / 2 := by
      have hnn : 0 ≤ k - nx := by omega
      have hz : ((k - nx).toNat : ℤ) = k - nx := Int.toNat_of_nonneg hnn
      have hz2 : ((nt - nx - 1).toNat : ℤ) = nt - nx - 1 := Int.toNat_of_nonneg (by omega)
      omega
    rw [hfl, htoNat]
    exact hne

/-- **§1, Remark 1** (sharpness of `3 + 2√2` in Theorem 1 for `YoungStripeDiagram`): for every
`α < 3 + 2√2`, there exist positive integers `w, h` with `h / w > α` for which
`oddStepCount w h > evenStepCount w h ↔ Odd w` fails. -/
theorem exists_young_outside_counterexample_below_bound {α : ℝ}
    (hα : α < 3 + 2 * Real.sqrt 2) :
    ∃ (w h : ℕ), 0 < w ∧ 0 < h ∧ (h : ℝ) / (w : ℝ) > α ∧
      ¬ (oddStepCount w h > evenStepCount w h ↔ Odd w) := by
  set β : ℝ := max α 1
  have hβ1 : 1 ≤ β := le_max_right _ _
  have hβα : α ≤ β := le_max_left _ _
  have hβ_lt : β < 3 + 2 * Real.sqrt 2 := max_lt hα (by linarith [Real.sqrt_nonneg 2])
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  set v_base : ℝ := (β - 1) / (β + 1)
  have hv_base_nn : 0 ≤ v_base := div_nonneg (by linarith) (by linarith)
  have hv_base_lt : v_base < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by linarith) hsqrt2_pos, one_mul]
    have h_alg : (β + 1) - (β - 1) * Real.sqrt 2 =
        (Real.sqrt 2 - 1) * (3 + 2 * Real.sqrt 2 - β) +
          (4 - 2 * Real.sqrt 2 ^ 2) := by ring
    have hsqrt2_gt1 : 1 < Real.sqrt 2 := by nlinarith
    nlinarith
  set v₀ : ℝ := (v_base + 1 / Real.sqrt 2) / 2
  have hv₀_lt : v₀ < 1 / Real.sqrt (1 + (1 : ℝ) ^ 2) := by
    rw [show (1 + (1 : ℝ) ^ 2 : ℝ) = 2 by norm_num]
    dsimp [v₀]; linarith
  have hv₀_gt : v_base < v₀ := by dsimp [v₀]; linarith
  have hdiff_pos : 0 < v₀ - v_base := sub_pos.mpr hv₀_gt
  obtain ⟨N, hN⟩ := exists_nat_gt ((β - 1) / ((β + 1) * (v₀ - v_base)))
  obtain ⟨x, t, htN, hodd, hlo, hhi, hne0, hsign_ne⟩ :=
    exists_nonzero_sign_ne_below_peak_eps1 zero_lt_one le_rfl v₀ hv₀_lt (max N 1)
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) htN
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hv_pos : 0 < (x : ℝ) / (t : ℝ) := lt_of_lt_of_le (by linarith) hlo
  have hx_pos : 0 < x := Int.cast_pos.mp ((div_pos_iff_of_pos_right ht_pos).mp hv_pos)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hv_lt1 : (x : ℝ) / (t : ℝ) < 1 := by
    have h1 : 1 / Real.sqrt (1 + (1 : ℝ) ^ 2) < 1 := by
      rw [show (1 + (1 : ℝ) ^ 2 : ℝ) = 2 by norm_num, div_lt_one hsqrt2_pos]
      exact hsqrt2_gt1
    exact hhi.trans h1
  have hx_lt_t : x < (t : ℤ) := by
    exact_mod_cast (div_lt_one ht_pos).mp hv_lt1
  let w : ℕ := ((t : ℤ) - x + 1).toNat / 2
  let h : ℕ := ((t : ℤ) + x + 1).toNat / 2
  have hw1 : 1 ≤ w := by obtain ⟨q, hq⟩ := hodd; dsimp [w]; omega
  have hh1 : 1 ≤ h := by obtain ⟨q, hq⟩ := hodd; dsimp [h]; omega
  have hwh_sub : (h : ℝ) - (w : ℝ) = (x : ℝ) := by
    obtain ⟨q, hq⟩ := hodd
    have hz : (h : ℤ) - (w : ℤ) = x := by dsimp [w, h]; omega
    exact_mod_cast hz
  have hwh_add : (h : ℝ) + (w : ℝ) - 1 = (t : ℝ) := by
    obtain ⟨q, hq⟩ := hodd
    have hz : (h : ℤ) + (w : ℤ) - 1 = (t : ℤ) := by dsimp [w, h]; omega
    exact_mod_cast hz
  have hw_pos_r : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
  have hratio_gt_β : (h : ℝ) / (w : ℝ) > β := by
    have hN_lt_t : (β - 1) / ((β + 1) * (v₀ - v_base)) < (t : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) htN))
    have hrem : (β - 1) / ((β + 1) * (t : ℝ)) < v₀ - v_base := by
      rw [div_lt_iff₀ (by positivity)] at hN_lt_t ⊢
      linarith
    have hx_gt : v_base + (β - 1) / ((β + 1) * (t : ℝ)) < (x : ℝ) / (t : ℝ) := by linarith
    have hx_mul : (β - 1) * ((t : ℝ) + 1) < (β + 1) * (x : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hx_gt (by positivity : 0 < (β + 1) * (t : ℝ))
      dsimp [v_base] at hmul
      have h1 : ((β - 1) / (β + 1) + (β - 1) / ((β + 1) * (t : ℝ))) * ((β + 1) * (t : ℝ)) =
          (β - 1) * ((t : ℝ) + 1) := by
        field_simp [show β + 1 ≠ 0 by linarith, ht_pos.ne']
      have h2 : (x : ℝ) / (t : ℝ) * ((β + 1) * (t : ℝ)) = (β + 1) * (x : ℝ) := by
        field_simp [ht_pos.ne']
      linarith
    have hdiv : β < ((t : ℝ) + (x : ℝ) + 1) / ((t : ℝ) - (x : ℝ) + 1) := by
      have hden_pos : 0 < (t : ℝ) - (x : ℝ) + 1 := by
        have : (x : ℝ) < (t : ℝ) := Int.cast_lt.mpr hx_lt_t
        linarith
      rw [lt_div_iff₀ hden_pos]
      linarith
    have heq : ((t : ℝ) + (x : ℝ) + 1) / ((t : ℝ) - (x : ℝ) + 1) = (h : ℝ) / (w : ℝ) := by
      rw [← hwh_sub, ← hwh_add]
      ring_nf
    rwa [heq] at hdiv
  refine ⟨w, h, hw1, hh1, lt_of_le_of_lt hβα hratio_gt_β, fun hiff ↦ ?_⟩
  have hiff_pos := oddStepCount_gt_evenStepCount_iff_tildeA1_pos hw1 hh1
  have hcast_x : ((h : ℤ) : ℝ) - ((w : ℤ) : ℝ) = (x : ℝ) := hwh_sub
  have hcast_t : ((h + w - 1 : ℕ) : ℝ) = (t : ℝ) := by
    have hle : 1 ≤ h + w := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, hwh_add]
  have hexp : ((t : ℤ) - x - 1).toNat / 2 = w - 1 := by
    obtain ⟨q, hq⟩ := hodd
    dsimp [w]
    omega
  rw [hcast_x, hcast_t] at hiff_pos
  rw [hexp] at hsign_ne
  rcases Nat.even_or_odd w with hw_ev | hw_odd
  · have hpos : 0 < tildeA1 (x : ℝ) (t : ℝ) 1 1 := by
      rcases lt_trichotomy (tildeA1 (x : ℝ) (t : ℝ) 1 1) 0 with hneg | h0 | hpos
      · exfalso
        apply hsign_ne
        rw [Real.sign_of_neg hneg]
        rcases hw_ev with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by omega
        rw [show w - 1 = 2 * (q - 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      · exact absurd h0 hne0
      · exact hpos
    exact (Nat.not_odd_iff_even.mpr hw_ev) (hiff.mp (hiff_pos.mpr hpos))
  · have hgt := hiff.mpr hw_odd
    have hpos := hiff_pos.mp hgt
    apply hsign_ne
    rw [Real.sign_of_pos hpos]
    rcases hw_odd with ⟨q, hq⟩
    rw [show w - 1 = 2 * q by omega, pow_mul]
    norm_num

/-- Canonical `YoungDiagram` corner-count version of §1, Remark 1: for every `α < 3 + 2√2`,
there exist positive integers `w, h` with `h / w > α` for which
`(oddCornerYoungDiagrams w h).card > (evenCornerYoungDiagrams w h).card ↔ Odd w` fails. -/
theorem card_oddCornerYoungDiagrams_counterexample_below_bound {α : ℝ}
    (hα : α < 3 + 2 * Real.sqrt 2) :
    ∃ (w h : ℕ), 0 < w ∧ 0 < h ∧ (h : ℝ) / (w : ℝ) > α ∧
      ¬ ((oddCornerYoungDiagrams w h).card > (evenCornerYoungDiagrams w h).card ↔ Odd w) := by
  obtain ⟨w, h, hw, hh1, hratio, hnot⟩ :=
    exists_young_outside_counterexample_below_bound (α := α) hα
  refine ⟨w, h, hw, hh1, hratio, ?_⟩
  rwa [← oddStepCount_eq_card_oddCornerYoungDiagrams hw hh1,
    ← evenStepCount_eq_card_evenCornerYoungDiagrams hw hh1]

end Papers.arxiv_2210_07306

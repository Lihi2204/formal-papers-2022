module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Zoltán Kiss, Péter L. Simon, "On
   parameter identifiability in network-based epidemic models", arXiv:2208.07543,
   https://arxiv.org/abs/2208.07543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07543.CompartmentalSIR
public import Papers.arxiv_2208_07543.PairwiseProposition
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source Discrepancy Counterexamples and Repairs

Compiles explicit counterexamples and repaired statements for the two formalization discrepancies
identified in Kiss and Simon (`arXiv:2208.07543`):

1. **Section 3, line 197 and Eq. (2) (final-size sign)**: the source writes
   $\tau n r_\infty = \gamma \ln(1 - r_\infty)$ and $\tau n r_\infty - \gamma \ln(1 - r_\infty) = 0$
   for the rearrangement of $R_\infty = N - S_0 \exp(-\tau n R_\infty / (N \gamma))$ with $S_0 = N$
   and $r_\infty = R_\infty / N \in (0, 1)$. For all $\tau, n, \gamma > 0$ and
   $r_\infty \in (0, 1)$, $\tau n r_\infty - \gamma \ln(1 - r_\infty) > 0$, whereas the exact
   rearrangement is $\tau n r_\infty + \gamma \ln(1 - r_\infty) = 0$.
2. **Section 4, proof of Proposition 1 (uniformity of $\overline{b}$)**: the proof claims there
   exists a single $\overline{b} < 1$ (independent of $n$, used to define
   $\overline{a} = \overline{b}^2$) such that $h_n(b) > 0$ whenever $\overline{b} < b < 1$ and
   $n > 2$. For every fixed $b \in (0, 1)$, $h_n(b) \to -\infty$ as $n \to \infty$ (hence
   $h_n(b) < 0$ for large $n$), while Proposition 1 itself holds unconditionally because
   $b = a^{1/n}$ depends on $n$ and approaches $1$ at rate $O(1/n)$.

## Main declarations

- `Papers.arxiv_2208_07543.erratum_compartmentalSir_asWritten_pos`: disproof of the as-written
  final-size sign for all positive parameters.
- `Papers.arxiv_2208_07543.erratum_compartmentalSir_concrete_witness`: explicit positive
  epidemic witness on `(τ, n, γ, N, R_inf) = (Real.log 2, 2, 1, 1, 1 / 2)`.
- `Papers.arxiv_2208_07543.erratum_pairwiseH_fixed_b_eventually_neg`: disproof of the
  uniform-in-$n$ fixed-$b$ claim for every candidate $\overline{b} < 1$.

## Source correspondence

- `param_unindent_cikk_arxiv.tex`, Section 3 line 197 and
  Eq. (2) (line 202), and Section 4 Proposition 1 proof (lines 323–328).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07543

open Filter Topology

/-- For any positive `τ, n, γ` and any `r_inf ∈ (0, 1)`, the as-written expression
`τ * n * r_inf - γ * Real.log (1 - r_inf)` is strictly positive (hence nonzero). -/
theorem erratum_compartmentalSir_asWritten_pos {τ n γ r_inf : ℝ}
    (hτ : 0 < τ) (hn : 0 < n) (hγ : 0 < γ) (hr0 : 0 < r_inf) (hr1 : r_inf < 1) :
    0 < τ * n * r_inf - γ * Real.log (1 - r_inf) := by
  have h1r : 0 < 1 - r_inf := sub_pos.mpr hr1
  have hlog : Real.log (1 - r_inf) < 0 := Real.log_neg h1r (by linarith)
  have h1 : 0 < τ * n * r_inf := mul_pos (mul_pos hτ hn) hr0
  have h2 : γ * Real.log (1 - r_inf) < 0 := mul_neg_of_pos_of_neg hγ hlog
  linarith

/-- Concrete positive epidemic witness: `(τ, n, γ, N, R_inf) = (Real.log 2, 2, 1, 1, 1 / 2)`
has positive transmission rate and positive leading eigenvalue `lam = 2 * Real.log 2 - 1 > 0`,
satisfies `compartmentalSirFinalSizeRaw`, `compartmentalSirFinalSizeRel`, and
`compartmentalSirSystem`, while violating `τ * n * r_inf - γ * Real.log (1 - r_inf) = 0`. -/
theorem erratum_compartmentalSir_concrete_witness :
    let τ := Real.log 2
    let r_inf : ℝ := 1 / 2
    let lam := 2 * τ - 1
    0 < τ ∧ 0 < lam ∧ 0 < r_inf ∧ r_inf < 1 ∧
    compartmentalSirFinalSizeRaw τ 1 2 1 1 r_inf ∧
    compartmentalSirFinalSizeRel τ 1 2 r_inf ∧
    compartmentalSirSystem lam r_inf τ 1 2 ∧
    τ * 2 * r_inf - 1 * Real.log (1 - r_inf) ≠ 0 := by
  intro τ r_inf lam
  have hτ_pos : 0 < τ := Real.log_pos (by norm_num)
  have hexp4 : Real.exp 1 < (2 : ℝ) ^ 2 :=
    lt_trans Real.exp_one_lt_three (by norm_num)
  have hlog4 : (1 : ℝ) < Real.log (2 ^ 2) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp4
    simpa [Real.log_exp] using h
  have hlam_pos : 0 < lam := by
    dsimp [lam, τ]
    rw [Real.log_pow] at hlog4
    norm_num at hlog4
    linarith
  have hr0 : 0 < r_inf := by norm_num [r_inf]
  have hr1 : r_inf < 1 := by norm_num [r_inf]
  have h1r : 1 - r_inf = (2 : ℝ)⁻¹ := by norm_num [r_inf]
  have hrel : compartmentalSirFinalSizeRel τ 1 2 r_inf := by
    rw [compartmentalSirFinalSizeRel_def, h1r, Real.log_inv]
    dsimp [τ, r_inf]
    ring
  have hraw : compartmentalSirFinalSizeRaw τ 1 2 1 1 r_inf :=
    (compartmentalSirFinalSizeRel_iff one_ne_zero one_ne_zero
      (by simpa [r_inf] using hr1)).mpr (by simpa using hrel)
  have hsys : compartmentalSirSystem lam r_inf τ 1 2 := by
    rw [compartmentalSirSystem_def]
    refine ⟨by dsimp [lam]; ring, ?_⟩
    rw [compartmentalSirFinalSizeRel_def] at hrel
    exact hrel
  exact ⟨hτ_pos, hlam_pos, hr0, hr1, hraw, hrel, hsys,
    ne_of_gt (erratum_compartmentalSir_asWritten_pos hτ_pos zero_lt_two zero_lt_one hr0 hr1)⟩

/-- For every fixed `b ∈ (0, 1)`, `pairwiseH n b → -∞` as `n → ∞`, so `pairwiseH n b` is
eventually negative rather than positive uniformly in `n > 2`. -/
theorem erratum_pairwiseH_fixed_b_eventually_neg {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (fun n : ℝ ↦ pairwiseH n b) atTop atBot := by
  have hc_neg : 1 - b + Real.log b < 0 := by
    have hlog_lt := Real.log_lt_sub_one_of_pos hb0 (ne_of_lt hb1)
    linarith
  have hbm2 : Tendsto (fun n : ℝ ↦ b ^ (n - 2)) atTop (nhds 0) :=
    (tendsto_rpow_atTop_of_base_lt_one b (by linarith) hb1).comp
      (tendsto_atTop_add_const_right atTop (-2) tendsto_id)
  have hbm1 : Tendsto (fun n : ℝ ↦ b ^ (n - 1)) atTop (nhds 0) :=
    (tendsto_rpow_atTop_of_base_lt_one b (by linarith) hb1).comp
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have hslope : Tendsto (fun n : ℝ ↦ pairwiseH n b / n) atTop (nhds (1 - b + Real.log b)) := by
    have hlim : Tendsto
        (fun n : ℝ ↦ (1 - b) * (1 - b ^ (n - 2)) +
          (1 - 2 / n) * (1 + b ^ (n - 2) - 2 * b ^ (n - 1)) * Real.log b)
        atTop (nhds ((1 - b) * (1 - 0) + (1 - 0) * (1 + 0 - 2 * 0) * Real.log b)) :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hbm2)).add
        (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).mul
          ((tendsto_const_nhds.add hbm2).sub (hbm1.const_mul 2))).mul tendsto_const_nhds))
    have hsim : (1 - b) * (1 - (0 : ℝ)) + (1 - (0 : ℝ)) * (1 + 0 - 2 * 0) * Real.log b =
        1 - b + Real.log b := by ring
    rw [hsim] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    have hn_ne : n ≠ 0 := ne_of_gt hn
    rw [pairwiseH_def]
    field_simp [hn_ne]
  have hmul : Tendsto (fun n : ℝ ↦ (pairwiseH n b / n) * n) atTop atBot :=
    Filter.Tendsto.neg_mul_atTop hc_neg hslope tendsto_id
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  exact div_mul_cancel₀ _ (ne_of_gt hn)

/-- Witness for any candidate `b_bar < 1`: choosing `b = max (1 / 2) ((b_bar + 1) / 2) ∈
(b_bar, 1)` gives `n > 2` with `pairwiseH n b < 0`. -/
theorem erratum_pairwiseH_exists_neg_of_lt_one {b_bar : ℝ} (hb : b_bar < 1) :
    ∃ b : ℝ, b_bar < b ∧ b < 1 ∧ ∃ n : ℝ, 2 < n ∧ pairwiseH n b < 0 := by
  set b := max (1 / 2 : ℝ) ((b_bar + 1) / 2)
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb_gt : b_bar < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith)
  have hev := (erratum_pairwiseH_fixed_b_eventually_neg hb0 hb1).eventually (eventually_lt_atBot 0)
  obtain ⟨n, hn_neg, hn_gt⟩ := (hev.and (eventually_gt_atTop (2 : ℝ))).exists
  exact ⟨b, hb_gt, hb1, n, hn_gt, hn_neg⟩

end Papers.arxiv_2208_07543

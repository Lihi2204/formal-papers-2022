module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Discrete Age
   of Information of Infinite Size Status Updating System", arXiv:2204.11532 (v1),
   https://arxiv.org/abs/2204.11532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11532.OptimalLoad

/-!
# Crossovers, Cumulative Distributions, and Continuous-Time Scaling Limits

Comparative crossover analysis between size-1 and infinite-size status updating systems, exact
closed-form cumulative distribution functions (CDFs) $\Pr\{\Delta \le n\}$ and complementary tail
probabilities $\Pr\{\Delta \ge n\}$ for $Ber/Geo/1/1$ and $Ber/Geo/1/\infty$, and the continuous
scaling limit $\lim_{\gamma \to 0^+} \gamma \overline{\Delta}_{Ber/Geo/1/c} =
\mu \overline{\Delta}_{M/M/1/c}$ for $c \in \{1, \infty\}$ together with convergence of the optimal
traffic intensity $\rho^*(\gamma) \to \rho^*_{M/M/1/\infty}$.

## Main declarations

- `Papers.arxiv_2204_11532.aoiInfMeanByLoad_sub_aoiOneMeanByLoad`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_lt_aoiOneMeanByLoad_of_lt`,
  `Papers.arxiv_2204_11532.aoiOneMeanByLoad_lt_aoiInfMeanByLoad_of_gt`,
  `Papers.arxiv_2204_11532.mm1InfMean_sub_mm11Mean`,
  `Papers.arxiv_2204_11532.aoiMean_crossover_witnesses`: exact crossover threshold
  $\rho^2 (1 - \gamma) + 2 \rho = 1$ between size-1 and size-$\infty$ discrete average AoI, plus
  concrete light- and moderate-traffic witnesses.
- `Papers.arxiv_2204_11532.aoiOneTailProb`, `Papers.arxiv_2204_11532.aoiInfTailProb`,
  `Papers.arxiv_2204_11532.hasSum_aoiOneMarginal_add`,
  `Papers.arxiv_2204_11532.hasSum_aoiInfMarginal_add`,
  `Papers.arxiv_2204_11532.aoiOneCDF`, `Papers.arxiv_2204_11532.aoiInfCDF`,
  `Papers.arxiv_2204_11532.aoiOneCDF_eq`, `Papers.arxiv_2204_11532.aoiInfCDF_eq`,
  `Papers.arxiv_2204_11532.aoiOneCDF_strictMono`,
  `Papers.arxiv_2204_11532.aoiInfCDF_strictMono`,
  `Papers.arxiv_2204_11532.tendsto_aoiOneCDF_atTop`,
  `Papers.arxiv_2204_11532.tendsto_aoiInfCDF_atTop`,
  `Papers.arxiv_2204_11532.aoiInfCDF_one_lt_aoiOneCDF_one`,
  `Papers.arxiv_2204_11532.aoiOneTailProb_two_lt_aoiInfTailProb_two`: cumulative distribution
  functions $\Pr\{\Delta \le n\}$ and complementary tail probabilities $\Pr\{\Delta \ge n\}$,
  closed forms, strict monotonicity, convergence to `1`, and dominance at $n = 1$ / $n = 2$.
- `Papers.arxiv_2204_11532.mul_mm11Mean_eq`,
  `Papers.arxiv_2204_11532.tendsto_mul_aoiOneMeanByLoad_zero`,
  `Papers.arxiv_2204_11532.mul_mm1InfMean_eq`,
  `Papers.arxiv_2204_11532.tendsto_mul_aoiInfMeanByLoad_zero`,
  `Papers.arxiv_2204_11532.tendsto_aoiInfOptimalLoad_zero`: continuous scaling correspondence as
  $\gamma \to 0^+$.

## Source correspondence

Labels below refer to `bare_conf.tex` (`arXiv:2204.11532v1`):

- Section IV Figs. 2(a)–2(c) (`\label{fig_aoi}`, `\label{fig_11}`–`\label{fig_13}`, lines 879–894):
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_sub_aoiOneMeanByLoad`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_lt_aoiOneMeanByLoad_of_lt`,
  `Papers.arxiv_2204_11532.aoiOneMeanByLoad_lt_aoiInfMeanByLoad_of_gt`,
  `Papers.arxiv_2204_11532.aoiMean_crossover_witnesses`,
  `Papers.arxiv_2204_11532.aoiOneCDF`, `Papers.arxiv_2204_11532.aoiInfCDF`,
  `Papers.arxiv_2204_11532.aoiOneCDF_eq`, `Papers.arxiv_2204_11532.aoiInfCDF_eq`,
  `Papers.arxiv_2204_11532.aoiInfCDF_one_lt_aoiOneCDF_one`,
  `Papers.arxiv_2204_11532.aoiOneTailProb_two_lt_aoiInfTailProb_two`.
- Section IV continuous scaling relationship (display at lines 898–900):
  `Papers.arxiv_2204_11532.tendsto_mul_aoiOneMeanByLoad_zero`,
  `Papers.arxiv_2204_11532.tendsto_mul_aoiInfMeanByLoad_zero`,
  `Papers.arxiv_2204_11532.tendsto_aoiInfOptimalLoad_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section SizeOneVsSizeInfCrossover

/-- Exact algebraic difference between infinite-size and size-1 discrete average AoI at load `ρ`
when `γ ≠ 0, 1`, `ρ ≠ 0, 1`, and `1 + (1 - γ) * ρ ≠ 0`. -/
theorem aoiInfMeanByLoad_sub_aoiOneMeanByLoad {γ ρ : ℝ}
    (hq0 : γ ≠ 0) (hq1 : γ ≠ 1) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hden : 1 + (1 - γ) * ρ ≠ 0) :
    aoiInfMeanByLoad γ ρ - aoiOneMeanByLoad γ ρ =
      ρ * (1 - γ) * (ρ ^ 2 * (1 - γ) + 2 * ρ - 1) /
        (γ * (1 - ρ) * (1 + (1 - γ) * ρ)) := by
  rw [aoiInfMeanByLoad_def, aoiOneMeanByLoad_def]
  have h1q : 1 - γ ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  have hden' : 1 / (1 - γ) + ρ ≠ 0 := by
    intro h
    have hmul : (1 - γ) * (1 / (1 - γ) + ρ) = 0 := by rw [h, mul_zero]
    have hexp : (1 - γ) * (1 / (1 - γ) + ρ) = 1 + (1 - γ) * ρ := by field_simp [h1q]
    exact hden (hexp ▸ hmul)
  field_simp [hq0, h1q, hρ0, h1ρ, hden, hden']
  ring

/-- Light-traffic advantage of infinite buffer capacity: when `ρ^2 * (1 - γ) + 2 * ρ < 1`
(`0 < γ < 1`, `0 < ρ < 1`), `overline{Δ}_{Ber/Geo/1/∞} < overline{Δ}_1`. -/
theorem aoiInfMeanByLoad_lt_aoiOneMeanByLoad_of_lt {γ ρ : ℝ}
    (hq0 : 0 < γ) (hq1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcross : ρ ^ 2 * (1 - γ) + 2 * ρ < 1) :
    aoiInfMeanByLoad γ ρ < aoiOneMeanByLoad γ ρ := by
  have h1q : 0 < 1 - γ := sub_pos.mpr hq1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden : 0 < 1 + (1 - γ) * ρ := by positivity
  rw [← sub_pos,
    ← neg_sub (aoiInfMeanByLoad γ ρ) (aoiOneMeanByLoad γ ρ),
    aoiInfMeanByLoad_sub_aoiOneMeanByLoad hq0.ne' hq1.ne hρ0.ne' hρ1.ne hden.ne']
  have hnum : 0 < 1 - (ρ ^ 2 * (1 - γ) + 2 * ρ) := sub_pos.mpr hcross
  have heq : -(ρ * (1 - γ) * (ρ ^ 2 * (1 - γ) + 2 * ρ - 1) /
      (γ * (1 - ρ) * (1 + (1 - γ) * ρ))) =
      ρ * (1 - γ) * (1 - (ρ ^ 2 * (1 - γ) + 2 * ρ)) /
        (γ * (1 - ρ) * (1 + (1 - γ) * ρ)) := by
    ring
  rw [heq]
  positivity

/-- Heavy-traffic advantage of size-1 packet replacement: when `1 < ρ^2 * (1 - γ) + 2 * ρ`
(`0 < γ < 1`, `0 < ρ < 1`), `overline{Δ}_1 < overline{Δ}_{Ber/Geo/1/∞}`. -/
theorem aoiOneMeanByLoad_lt_aoiInfMeanByLoad_of_gt {γ ρ : ℝ}
    (hq0 : 0 < γ) (hq1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcross : 1 < ρ ^ 2 * (1 - γ) + 2 * ρ) :
    aoiOneMeanByLoad γ ρ < aoiInfMeanByLoad γ ρ := by
  have h1q : 0 < 1 - γ := sub_pos.mpr hq1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden : 0 < 1 + (1 - γ) * ρ := by positivity
  rw [← sub_pos, aoiInfMeanByLoad_sub_aoiOneMeanByLoad hq0.ne' hq1.ne hρ0.ne' hρ1.ne hden.ne']
  have hnum : 0 < ρ ^ 2 * (1 - γ) + 2 * ρ - 1 := sub_pos.mpr hcross
  positivity

/-- Exact algebraic difference between continuous `M/M/1/∞` and `M/M/1/1` average AoI when
`μ ≠ 0` and `ρ ≠ 0, 1, -1`. -/
theorem mm1InfMean_sub_mm11Mean {μ ρ : ℝ}
    (hμ0 : μ ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hρn1 : ρ ≠ -1) :
    mm1InfMean μ ρ - mm11Mean μ ρ = ρ * (ρ ^ 2 + 2 * ρ - 1) / (μ * (1 - ρ) * (1 + ρ)) := by
  rw [mm1InfMean_def, mm11Mean_def]
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  have h1pρ : 1 + ρ ≠ 0 := by intro h; exact hρn1 (by linarith)
  field_simp [hμ0, hρ0, h1ρ, h1pρ]
  ring

/-- Concrete crossover witnesses at service rate `γ = 1 / 2`: for `p = 1 / 10` (`ρ = 1 / 5`)
`overline{Δ}_{Ber/Geo/1/∞} < overline{Δ}_1`, whereas for `p = 1 / 4` (`ρ = 1 / 2`)
`overline{Δ}_1 < overline{Δ}_{Ber/Geo/1/∞}`. -/
theorem aoiMean_crossover_witnesses :
    aoiInfMean (1 / 10) (1 / 2) < aoiOneMean (1 / 10) (1 / 2) ∧
      aoiOneMean (1 / 4) (1 / 2) < aoiInfMean (1 / 4) (1 / 2) := by
  rw [aoiInfMean_def, aoiOneMean_def, aoiInfMean_def, aoiOneMean_def]
  norm_num

end SizeOneVsSizeInfCrossover

section CumulativeAndTailDistributions

/-- Complementary cumulative probability `Pr{Δ_1 ≥ n} = ∑_{k=0}^∞ Pr{Δ_1 = n + k}` of the size-1
`Ber/Geo/1/1` stationary AoI. -/
noncomputable def aoiOneTailProb (p γ : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, aoiOneMarginal p γ (n + k)

/-- Definitional equation for `aoiOneTailProb`. -/
lemma aoiOneTailProb_def (p γ : ℝ) (n : ℕ) :
    aoiOneTailProb p γ n = ∑' k : ℕ, aoiOneMarginal p γ (n + k) := rfl

/-- Exact series and closed-form formula for the tail probability `Pr{Δ_1 ≥ n}` (`n ≥ 1`) of
`Ber/Geo/1/1`. -/
theorem hasSum_aoiOneMarginal_add {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ aoiOneMarginal p γ (n + k))
      ((1 - p) * γ ^ 2 * (γ * (1 - p) ^ n - p * (1 - γ) ^ n) /
          ((p + γ - p * γ) * (γ - p) ^ 2) -
        p ^ 2 * (1 - γ + (n : ℝ) * γ) * (1 - γ) ^ n /
          ((p + γ - p * γ) * (γ - p))) := by
  have hpg_pos : 0 < p + γ - p * γ := by nlinarith
  have hgp' : γ - p ≠ 0 := sub_ne_zero.mpr hgp
  set denom : ℝ := (p + γ - p * γ) * (γ - p) ^ 2
  set C12 : ℝ := p * (1 - p) * γ ^ 3 / denom
  set C3 : ℝ := (p * γ) ^ 2 / ((p + γ - p * γ) * (γ - p))
  have hs1 := (hasSum_one_sub_pow_add hp0 hp1 n).mul_left C12
  have hs2 := (hasSum_one_sub_pow_add hq0 hq1 n).mul_left C12
  have hs3 := (hasSum_add_mul_one_sub_pow hq0 hq1 n).mul_left C3
  have htot := (hs1.sub hs2).sub hs3
  have hfn : (fun k : ℕ ↦
      C12 * (1 - p) ^ (n + k) - C12 * (1 - γ) ^ (n + k) -
        C3 * (((n + k : ℕ) : ℝ) * (1 - γ) ^ (n + k))) =
      fun k : ℕ ↦ aoiOneMarginal p γ (n + k) := by
    ext k
    rw [aoiOneMarginal_of_one_le p γ (by omega)]
    dsimp only [C12, C3, denom]
    ring
  have hval : C12 * ((1 - p) ^ n / p) - C12 * ((1 - γ) ^ n / γ) -
      C3 * ((1 - γ) ^ n * (1 - γ + (n : ℝ) * γ) / γ ^ 2) =
      (1 - p) * γ ^ 2 * (γ * (1 - p) ^ n - p * (1 - γ) ^ n) / denom -
        p ^ 2 * (1 - γ + (n : ℝ) * γ) * (1 - γ) ^ n / ((p + γ - p * γ) * (γ - p)) := by
    dsimp only [C12, C3, denom]
    field_simp [hp0.ne', hq0.ne', hpg_pos.ne', hgp']
  rwa [hfn, hval] at htot

/-- Closed-form evaluation of `aoiOneTailProb p γ n` for `n ≥ 1`. -/
theorem aoiOneTailProb_eq {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) {n : ℕ} (hn : 1 ≤ n) :
    aoiOneTailProb p γ n =
      (1 - p) * γ ^ 2 * (γ * (1 - p) ^ n - p * (1 - γ) ^ n) /
          ((p + γ - p * γ) * (γ - p) ^ 2) -
        p ^ 2 * (1 - γ + (n : ℝ) * γ) * (1 - γ) ^ n /
          ((p + γ - p * γ) * (γ - p)) :=
  (hasSum_aoiOneMarginal_add hp0 hp1 hq0 hq1 hgp hn).tsum_eq

/-- Complementary cumulative probability `Pr{Δ_{Ber/Geo/1/∞} ≥ n}` of the infinite-size
stationary AoI. -/
noncomputable def aoiInfTailProb (p γ : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, aoiInfMarginal p γ (n + k)

/-- Definitional equation for `aoiInfTailProb`. -/
lemma aoiInfTailProb_def (p γ : ℝ) (n : ℕ) :
    aoiInfTailProb p γ n = ∑' k : ℕ, aoiInfMarginal p γ (n + k) := rfl

/-- Exact series and closed-form formula for the tail probability `Pr{Δ_{Ber/Geo/1/∞} ≥ n}`
(`n ≥ 1`, `0 < p < γ < 1`). -/
theorem hasSum_aoiInfMarginal_add {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ aoiInfMarginal p γ (n + k))
      (γ * ((1 - p) ^ n - (1 - γ) ^ n) / (γ - p) +
        ((1 - γ) / (1 - p)) ^ (n - 1) -
        (p * ((n - 1 : ℕ) : ℝ) + γ) * (1 - γ) ^ (n - 1)) := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hgp : γ - p ≠ 0 := (sub_pos.mpr hpg).ne'
  have hr0 : 0 < (γ - p) / (1 - p) := div_pos (sub_pos.mpr hpg) (sub_pos.mpr hp1)
  have hr1 : (γ - p) / (1 - p) < 1 := (div_lt_one (sub_pos.mpr hp1)).mpr (by linarith)
  have h1r : 1 - (γ - p) / (1 - p) = (1 - γ) / (1 - p) := by
    field_simp [h1p]
    ring
  have hs1 := (hasSum_one_sub_pow_add hp0 hp1 n).mul_left (p * γ / (γ - p))
  have hs2 := (hasSum_one_sub_pow_add hq0 hq1 (n - 1)).mul_left (p ^ 2 * (1 - γ) / (γ - p) + γ)
  have hs3 : HasSum (fun k : ℕ ↦
      ((γ - p) / (1 - p)) * ((1 - γ) / (1 - p)) ^ (n - 1 + k))
      (((γ - p) / (1 - p)) * (((1 - γ) / (1 - p)) ^ (n - 1) / ((γ - p) / (1 - p)))) := by
    have h := (hasSum_one_sub_pow_add hr0 hr1 (n - 1)).mul_left ((γ - p) / (1 - p))
    rwa [h1r] at h
  have hs4 := (hasSum_add_mul_one_sub_pow hq0 hq1 (n - 1)).mul_left (p * γ)
  have htot := ((hs1.sub hs2).add hs3).sub hs4
  have hfn : (fun k : ℕ ↦
      p * γ / (γ - p) * (1 - p) ^ (n + k) -
        (p ^ 2 * (1 - γ) / (γ - p) + γ) * (1 - γ) ^ (n - 1 + k) +
        (γ - p) / (1 - p) * ((1 - γ) / (1 - p)) ^ (n - 1 + k) -
        p * γ * (((n - 1 + k : ℕ) : ℝ) * (1 - γ) ^ (n - 1 + k))) =
      fun k : ℕ ↦ aoiInfMarginal p γ (n + k) := by
    ext k
    have hexp : n + k - 1 = n - 1 + k := by omega
    rw [aoiInfMarginal_of_one_le p γ (by omega), hexp, mul_assoc (p * γ)]
  have hval : p * γ / (γ - p) * ((1 - p) ^ n / p) -
      (p ^ 2 * (1 - γ) / (γ - p) + γ) * ((1 - γ) ^ (n - 1) / γ) +
      (γ - p) / (1 - p) * (((1 - γ) / (1 - p)) ^ (n - 1) / ((γ - p) / (1 - p))) -
      p * γ * ((1 - γ) ^ (n - 1) * (1 - γ + ((n - 1 : ℕ) : ℝ) * γ) / γ ^ 2) =
      γ * ((1 - p) ^ n - (1 - γ) ^ n) / (γ - p) +
        ((1 - γ) / (1 - p)) ^ (n - 1) -
        (p * ((n - 1 : ℕ) : ℝ) + γ) * (1 - γ) ^ (n - 1) := by
    have hpn : (1 - p) ^ n = (1 - p) ^ (n - 1) * (1 - p) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hqn : (1 - γ) ^ n = (1 - γ) ^ (n - 1) * (1 - γ) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpn, hqn, div_pow]
    field_simp [hp0.ne', h1p, hq0.ne', hgp]
    ring
  rwa [hfn, hval] at htot

/-- Closed-form evaluation of `aoiInfTailProb p γ n` for `n ≥ 1`. -/
theorem aoiInfTailProb_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    aoiInfTailProb p γ n =
      γ * ((1 - p) ^ n - (1 - γ) ^ n) / (γ - p) +
        ((1 - γ) / (1 - p)) ^ (n - 1) -
        (p * ((n - 1 : ℕ) : ℝ) + γ) * (1 - γ) ^ (n - 1) :=
  (hasSum_aoiInfMarginal_add hp0 hpg hq1 hn).tsum_eq

private lemma sum_range_succ_eq_sum_Icc {f : ℕ → ℝ} (hf0 : f 0 = 0) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f k) = ∑ k ∈ Finset.Icc 1 n, f k := by
  have heq : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [heq, Finset.sum_insert (by simp), hf0, zero_add]

/-- Cumulative distribution function `Pr{Δ_1 ≤ n} = ∑_{k=1}^n Pr{Δ_1 = k}` of the size-1
`Ber/Geo/1/1` stationary AoI. -/
noncomputable def aoiOneCDF (p γ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, aoiOneMarginal p γ k

/-- Definitional equation for `aoiOneCDF`. -/
lemma aoiOneCDF_def (p γ : ℝ) (n : ℕ) :
    aoiOneCDF p γ n = ∑ k ∈ Finset.Icc 1 n, aoiOneMarginal p γ k := rfl

/-- At `n = 0`, `aoiOneCDF p γ 0 = 0`. -/
@[simp]
lemma aoiOneCDF_zero (p γ : ℝ) :
    aoiOneCDF p γ 0 = 0 := by
  simp [aoiOneCDF_def]

/-- Exact complement relation `aoiOneCDF p γ n = 1 - aoiOneTailProb p γ (n + 1)`. -/
theorem aoiOneCDF_eq_one_sub_tailProb {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) (n : ℕ) :
    aoiOneCDF p γ n = 1 - aoiOneTailProb p γ (n + 1) := by
  have hsum := (hasSum_nat_add_iff' (f := aoiOneMarginal p γ) (n + 1)).mpr
    (hasSum_aoiOneMarginal hp0 hp1 hq0 hq1 hgp)
  rw [sum_range_succ_eq_sum_Icc (aoiOneMarginal_zero p γ) n, ← aoiOneCDF_def] at hsum
  have hfn : (fun k : ℕ ↦ aoiOneMarginal p γ (k + (n + 1))) =
      fun k : ℕ ↦ aoiOneMarginal p γ (n + 1 + k) := by
    ext k; rw [Nat.add_comm]
  rw [hfn] at hsum
  have htail : aoiOneTailProb p γ (n + 1) = 1 - aoiOneCDF p γ n := by
    rw [aoiOneTailProb_def, hsum.tsum_eq]
  linarith

/-- Closed-form evaluation of `aoiOneCDF p γ n` for all `n : ℕ`. -/
theorem aoiOneCDF_eq {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) (n : ℕ) :
    aoiOneCDF p γ n =
      1 - ((1 - p) * γ ^ 2 * (γ * (1 - p) ^ (n + 1) - p * (1 - γ) ^ (n + 1)) /
          ((p + γ - p * γ) * (γ - p) ^ 2) -
        p ^ 2 * (1 - γ + ((n + 1 : ℕ) : ℝ) * γ) * (1 - γ) ^ (n + 1) /
          ((p + γ - p * γ) * (γ - p))) := by
  rw [aoiOneCDF_eq_one_sub_tailProb hp0 hp1 hq0 hq1 hgp n,
    aoiOneTailProb_eq hp0 hp1 hq0 hq1 hgp (by omega)]

/-- Strict monotonicity of `aoiOneCDF p γ` over `ℕ`. -/
theorem aoiOneCDF_strictMono {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    StrictMono (aoiOneCDF p γ) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [aoiOneCDF_def, aoiOneCDF_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  linarith [aoiOneMarginal_pos hp0 hp1 hq0 hq1 hgp (Nat.succ_pos n)]

/-- Convergence `lim_{n → ∞} aoiOneCDF p γ n = 1`. -/
theorem tendsto_aoiOneCDF_atTop {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    Tendsto (aoiOneCDF p γ) atTop (𝓝 1) := by
  have ht := (hasSum_aoiOneMarginal hp0 hp1 hq0 hq1 hgp).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hfn : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), aoiOneMarginal p γ k) = aoiOneCDF p γ := by
    ext n
    exact sum_range_succ_eq_sum_Icc (aoiOneMarginal_zero p γ) n
  rwa [Function.comp_def, hfn] at ht

/-- Cumulative distribution function `Pr{Δ_{Ber/Geo/1/∞} ≤ n} = ∑_{k=1}^n Pr{Δ = k}` of the
infinite-size `Ber/Geo/1/∞` stationary AoI. -/
noncomputable def aoiInfCDF (p γ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, aoiInfMarginal p γ k

/-- Definitional equation for `aoiInfCDF`. -/
lemma aoiInfCDF_def (p γ : ℝ) (n : ℕ) :
    aoiInfCDF p γ n = ∑ k ∈ Finset.Icc 1 n, aoiInfMarginal p γ k := rfl

/-- At `n = 0`, `aoiInfCDF p γ 0 = 0`. -/
@[simp]
lemma aoiInfCDF_zero (p γ : ℝ) :
    aoiInfCDF p γ 0 = 0 := by
  simp [aoiInfCDF_def]

/-- Exact complement relation `aoiInfCDF p γ n = 1 - aoiInfTailProb p γ (n + 1)`. -/
theorem aoiInfCDF_eq_one_sub_tailProb {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    (n : ℕ) :
    aoiInfCDF p γ n = 1 - aoiInfTailProb p γ (n + 1) := by
  have hsum := (hasSum_nat_add_iff' (f := aoiInfMarginal p γ) (n + 1)).mpr
    (hasSum_aoiInfMarginal hp0 hpg hq1)
  rw [sum_range_succ_eq_sum_Icc (aoiInfMarginal_zero p γ) n, ← aoiInfCDF_def] at hsum
  have hfn : (fun k : ℕ ↦ aoiInfMarginal p γ (k + (n + 1))) =
      fun k : ℕ ↦ aoiInfMarginal p γ (n + 1 + k) := by
    ext k; rw [Nat.add_comm]
  rw [hfn] at hsum
  have htail : aoiInfTailProb p γ (n + 1) = 1 - aoiInfCDF p γ n := by
    rw [aoiInfTailProb_def, hsum.tsum_eq]
  linarith

/-- Closed-form evaluation of `aoiInfCDF p γ n` for all `n : ℕ`. -/
theorem aoiInfCDF_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) (n : ℕ) :
    aoiInfCDF p γ n =
      1 - (γ * ((1 - p) ^ (n + 1) - (1 - γ) ^ (n + 1)) / (γ - p) +
        ((1 - γ) / (1 - p)) ^ n -
        (p * (n : ℝ) + γ) * (1 - γ) ^ n) := by
  rw [aoiInfCDF_eq_one_sub_tailProb hp0 hpg hq1 n,
    aoiInfTailProb_eq hp0 hpg hq1 (by omega), Nat.add_sub_cancel]

/-- Strict monotonicity of `aoiInfCDF p γ` over `ℕ`. -/
theorem aoiInfCDF_strictMono {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    StrictMono (aoiInfCDF p γ) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [aoiInfCDF_def, aoiInfCDF_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  linarith [aoiInfMarginal_pos hp0 hpg hq1 (Nat.succ_pos n)]

/-- Convergence `lim_{n → ∞} aoiInfCDF p γ n = 1`. -/
theorem tendsto_aoiInfCDF_atTop {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    Tendsto (aoiInfCDF p γ) atTop (𝓝 1) := by
  have ht := (hasSum_aoiInfMarginal hp0 hpg hq1).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hfn : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), aoiInfMarginal p γ k) = aoiInfCDF p γ := by
    ext n
    exact sum_range_succ_eq_sum_Icc (aoiInfMarginal_zero p γ) n
  rwa [Function.comp_def, hfn] at ht

/-- At `n = 1`, `Pr{Δ_{Ber/Geo/1/∞} = 1} < Pr{Δ_1 = 1}` for all `0 < p < γ < 1`, and
consequently the tail probability `Pr{Δ_1 ≥ 2} < Pr{Δ_{Ber/Geo/1/∞} ≥ 2}`. -/
theorem aoiOneTailProb_two_lt_aoiInfTailProb_two {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    aoiInfMarginal p γ 1 < aoiOneMarginal p γ 1 ∧
      aoiOneTailProb p γ 2 < aoiInfTailProb p γ 2 := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - γ := sub_pos.mpr hq1
  have hpg_pos : 0 < p + γ - p * γ := by nlinarith
  have h1 : aoiInfMarginal p γ 1 = p * (γ - p) / (1 - p) := by
    rw [aoiInfMarginal_one_eq_empty_one hp1.ne hpg.ne', aoiInfStationary_empty p γ 1 le_rfl]
    simp only [pow_one]
    field_simp [h1p.ne']
    ring
  have h2 : aoiOneMarginal p γ 1 = p * γ ^ 2 / (p + γ - p * γ) :=
    aoiOneMarginal_one_eq hpg_pos.ne' hpg.ne'
  have hdiff1 : aoiOneMarginal p γ 1 - aoiInfMarginal p γ 1 =
      p ^ 3 * (1 - γ) / ((1 - p) * (p + γ - p * γ)) := by
    rw [h1, h2]
    field_simp [h1p.ne', hpg_pos.ne']
    ring
  have hlt1 : aoiInfMarginal p γ 1 < aoiOneMarginal p γ 1 := by
    rw [← sub_pos, hdiff1]
    positivity
  refine ⟨hlt1, ?_⟩
  have hcdf1 := aoiOneCDF_eq_one_sub_tailProb hp0 hp1 hq0 hq1 hpg.ne' 1
  have hcdfInf := aoiInfCDF_eq_one_sub_tailProb hp0 hpg hq1 1
  simp only [aoiOneCDF_def, aoiInfCDF_def, Finset.Icc_self, Finset.sum_singleton] at hcdf1 hcdfInf
  linarith

/-- Strict cumulative probability ordering at `n = 1`: `aoiInfCDF p γ 1 < aoiOneCDF p γ 1` for all
`0 < p < γ < 1`. -/
theorem aoiInfCDF_one_lt_aoiOneCDF_one {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    aoiInfCDF p γ 1 < aoiOneCDF p γ 1 := by
  simp only [aoiInfCDF_def, aoiOneCDF_def, Finset.Icc_self, Finset.sum_singleton]
  exact (aoiOneTailProb_two_lt_aoiInfTailProb_two hp0 hpg hq1).1

end CumulativeAndTailDistributions

section ContinuousScalingLimit

/-- Scaling correspondence at `γ = 0` for size 1:
`μ * overline{Δ}_{M/M/1/1}(μ, ρ) = 1 + 1 / ρ + ρ / (1 + ρ)` for `μ ≠ 0`, `ρ ≠ 0`, and
`ρ ≠ -1`. -/
theorem mul_mm11Mean_eq {μ ρ : ℝ} (hμ0 : μ ≠ 0) (hρ0 : ρ ≠ 0) (hρn1 : ρ ≠ -1) :
    μ * mm11Mean μ ρ = 1 + 1 / ρ + ρ / (1 + ρ) := by
  have h1pρ : 1 + ρ ≠ 0 := by intro h; exact hρn1 (by linarith)
  rw [mm11Mean_def]
  field_simp [hμ0, hρ0, h1pρ]

/-- Scaling limit as `γ → 0⁺` for size 1:
`lim_{γ → 0⁺} γ * overline{Δ}_{Ber/Geo/1/1}(γ, ρ) = μ * overline{Δ}_{M/M/1/1}(μ, ρ)` for
`μ ≠ 0`, `ρ ≠ 0`, and `ρ ≠ -1`. -/
theorem tendsto_mul_aoiOneMeanByLoad_zero {μ ρ : ℝ} (hμ0 : μ ≠ 0) (hρ0 : ρ ≠ 0) (hρn1 : ρ ≠ -1) :
    Tendsto (fun γ : ℝ ↦ γ * aoiOneMeanByLoad γ ρ) (𝓝[>] 0) (𝓝 (μ * mm11Mean μ ρ)) := by
  have h1pρ : 1 + (1 - (0 : ℝ)) * ρ ≠ 0 := by
    simpa using show 1 + ρ ≠ 0 by intro h; exact hρn1 (by linarith)
  have hcont_den : ContinuousAt (fun γ : ℝ ↦ 1 + (1 - γ) * ρ) 0 := by fun_prop
  have hev_den : ∀ᶠ γ : ℝ in 𝓝[>] 0, 1 + (1 - γ) * ρ ≠ 0 :=
    (hcont_den.eventually_ne h1pρ).filter_mono nhdsWithin_le_nhds
  have hev : (fun γ : ℝ ↦ γ * aoiOneMeanByLoad γ ρ) =ᶠ[𝓝[>] 0]
      fun γ : ℝ ↦ (1 - γ) + 1 / ρ + ρ * (1 - γ) / (1 + (1 - γ) * ρ) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem, hev_den] with γ hγ hden
    have h1q : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
    have hden' : 1 / (1 - γ) + ρ ≠ 0 := by
      intro h
      have hmul : (1 - γ) * (1 / (1 - γ) + ρ) = 0 := by rw [h, mul_zero]
      have hexp : (1 - γ) * (1 / (1 - γ) + ρ) = 1 + (1 - γ) * ρ := by field_simp [h1q]
      exact hden (hexp ▸ hmul)
    rw [aoiOneMeanByLoad_def]
    field_simp [hγ.1.ne', h1q, hρ0, hden, hden']
  rw [tendsto_congr' hev, mul_mm11Mean_eq hμ0 hρ0 hρn1]
  have hcont : ContinuousAt (fun γ : ℝ ↦ (1 - γ) + 1 / ρ + ρ * (1 - γ) / (1 + (1 - γ) * ρ))
      0 := by
    fun_prop (disch := assumption)
  have hlim := hcont.tendsto
  have heq : (1 - (0 : ℝ)) + 1 / ρ + ρ * (1 - 0) / (1 + (1 - 0) * ρ) =
      1 + 1 / ρ + ρ / (1 + ρ) := by
    ring
  rw [heq] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Scaling correspondence at `γ = 0` for infinite size:
`μ * overline{Δ}_{M/M/1/∞}(μ, ρ) = 1 + 1 / ρ + ρ^2 / (1 - ρ)` for `μ ≠ 0`, `ρ ≠ 0`, and
`ρ ≠ 1`. -/
theorem mul_mm1InfMean_eq {μ ρ : ℝ} (hμ0 : μ ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    μ * mm1InfMean μ ρ = 1 + 1 / ρ + ρ ^ 2 / (1 - ρ) := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  rw [mm1InfMean_def]
  field_simp [hμ0, hρ0, h1ρ]

/-- Scaling limit as `γ → 0⁺` for infinite size:
`lim_{γ → 0⁺} γ * overline{Δ}_{Ber/Geo/1/∞}(γ, ρ) = μ * overline{Δ}_{M/M/1/∞}(μ, ρ)` for
`μ ≠ 0`, `ρ ≠ 0`, and `ρ ≠ 1`. -/
theorem tendsto_mul_aoiInfMeanByLoad_zero {μ ρ : ℝ} (hμ0 : μ ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    Tendsto (fun γ : ℝ ↦ γ * aoiInfMeanByLoad γ ρ) (𝓝[>] 0) (𝓝 (μ * mm1InfMean μ ρ)) := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  have hev : (fun γ : ℝ ↦ γ * aoiInfMeanByLoad γ ρ) =ᶠ[𝓝[>] 0]
      fun γ : ℝ ↦ (1 - γ) + 1 / ρ + ρ ^ 2 * (1 - γ) / (1 - ρ) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [aoiInfMeanByLoad_def]
    field_simp [hγ.ne', hρ0, h1ρ]
  rw [tendsto_congr' hev, mul_mm1InfMean_eq hμ0 hρ0 hρ1]
  have hcont : ContinuousAt (fun γ : ℝ ↦ (1 - γ) + 1 / ρ + ρ ^ 2 * (1 - γ) / (1 - ρ)) 0 := by
    fun_prop
  have hlim := hcont.tendsto
  have heq : (1 - (0 : ℝ)) + 1 / ρ + ρ ^ 2 * (1 - 0) / (1 - ρ) =
      1 + 1 / ρ + ρ ^ 2 / (1 - ρ) := by
    ring
  rw [heq] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Convergence of the discrete optimal traffic intensity `ρ*(γ) → ρ*_{M/M/1/∞}` as `γ → 0⁺`. -/
theorem tendsto_aoiInfOptimalLoad_zero :
    ∀ ε > 0, ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ (hq1 : γ < 1),
      |aoiInfOptimalLoad hq1 - mm1InfOptimalLoad| < ε := by
  intro ε hε0
  set c : ℝ := mm1InfOptimalLoad
  obtain ⟨hc0, hc1⟩ := mm1InfOptimalLoad_mem_Ioo
  set ρHi : ℝ := min (c + ε / 2) ((1 + c) / 2)
  have hc_hi : c < ρHi := lt_min (by linarith) (by linarith)
  have hhi_1 : ρHi < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hhi_0 : 0 < ρHi := hc0.trans hc_hi
  have hpoly_c : aoiInfLoadPoly 0 c = 0 :=
    (aoiInfLoadPoly_eq_zero_iff 0 c).mpr isMM1InfOptimalLoad_mm1InfOptimalLoad
  have hpoly_hi : aoiInfLoadPoly 0 ρHi < 0 := by
    have hlt := aoiInfLoadPoly_strictAntiOn zero_lt_one ⟨hc0, hc1⟩ ⟨hhi_0, hhi_1⟩ hc_hi
    linarith
  have hB : 0 < ρHi ^ 3 * (2 - ρHi) := by
    have h2 : 0 < 2 - ρHi := by linarith
    positivity
  set δ : ℝ := min 1 (-aoiInfLoadPoly 0 ρHi / (ρHi ^ 3 * (2 - ρHi)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (neg_pos.mpr hpoly_hi) hB)
  filter_upwards [Ioo_mem_nhdsGT hδ] with γ hγ hq1
  have hγ_lt : γ < -aoiInfLoadPoly 0 ρHi / (ρHi ^ 3 * (2 - ρHi)) :=
    lt_of_lt_of_le hγ.2 (min_le_right _ _)
  have hmul : γ * (ρHi ^ 3 * (2 - ρHi)) < -aoiInfLoadPoly 0 ρHi := (lt_div_iff₀ hB).mp hγ_lt
  have hpoly_γ_hi : aoiInfLoadPoly γ ρHi < 0 := by
    have heq : aoiInfLoadPoly γ ρHi = aoiInfLoadPoly 0 ρHi + γ * (ρHi ^ 3 * (2 - ρHi)) := by
      rw [aoiInfLoadPoly_def, aoiInfLoadPoly_def]
      ring
    linarith
  set d : ℝ := aoiInfOptimalLoad hq1
  obtain ⟨hd0, hd1⟩ := aoiInfOptimalLoad_mem_Ioo hq1
  have hc_lt_d : c < d := mm1InfOptimalLoad_lt_aoiInfOptimalLoad hγ.1 hq1
  have hpoly_γ_d : aoiInfLoadPoly γ d = 0 :=
    (aoiInfLoadPoly_eq_zero_iff γ d).mpr (isAoIInfOptimalLoad_aoiInfOptimalLoad hq1)
  have hd_lt_hi : d < ρHi := by
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have hlt' := aoiInfLoadPoly_strictAntiOn hq1 ⟨hhi_0, hhi_1⟩ ⟨hd0, hd1⟩ hlt
      linarith
    · rw [← heq] at hpoly_γ_d
      linarith
  have hhi_ub : ρHi ≤ c + ε / 2 := min_le_left _ _
  rw [abs_of_pos (sub_pos.mpr hc_lt_d)]
  linarith

end ContinuousScalingLimit

end Papers.arxiv_2204_11532

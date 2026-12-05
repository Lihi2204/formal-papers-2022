module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04407.QuadFormLDP
public import Papers.arxiv_2211_04407.PeriodicTiling
public import Papers.arxiv_2211_04407.EliasBassalygo

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.EReal.Operations

/-!
# Main Lower Bounds, Large-List Capacity, and Radius–Capacity Duality

This module completes the formalization of Yihan Zhang and Shashank Vatedka, *Multiple Packing:
Lower Bounds via Infinite Constellations* (`arXiv:2211.04407`,
`multipack-ppp-journal-mod2.tex` and `unbdd.tex`), proving:

1. **Finite-codebook existence**:
   from the uniform Chernoff tail bound `measure_pi_listAvgRadSq_le_exp_bound` and
   `exists_expurgated_finiteCodebook`, constructs finite codebooks $C_0 \subseteq [-K, K]^n$ of
   normalized logarithmic density
   $\ge \frac{1}{2}\ln\frac{L-1}{2\pi\mathrm{e}NL} - \frac{\ln L}{2(L-1)} - \varepsilon$
   and minimum average squared radius $> nN$.
2. **Main infinite-constellation lower bound (, `\eqref{eqn:lb-ppp}`,
   `\eqref{eqn:compare-lb-ppp}`)**: using $K_n = n^2$ and gap $W_n = n^{3/5}$ in
   `periodicTiling` (`unbdd.tex`), obtains unbounded $(N, L - 1)$-average-radius multiple packings
   proving
   $$\overline{C}_{L-1}(N) \ge \frac{1}{2}\ln\frac{L-1}{2\pi\mathrm{e}NL} -
     \frac{1}{2(L-1)}\ln L,$$
   along with the Minkowski specialization at $L = 2$ (line 1244), dominance over the
   Blachman–Few lower bound (`\eqref{eqn:compare-lb-bf-unbdd}`), and strict ordering against the
   Elias–Bassalygo upper bound (`\eqref{eqn:compare-eb-unbdd}`).
3. **Large-$L$ list-decoding capacities (,
   , `\eqref{eqn:compare-ld-cap-unbdd}`,
    item (2))**: explicit $L = O(\varepsilon^{-1}\ln \varepsilon^{-1})$
   packing construction near $\frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N}$ and equality
   $$\overline{C}_{\mathrm{LD}}(N) = C_{\mathrm{LD}}(N) = \frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N}.$$
4. **Radius–capacity duality (line 888) and unnormalized radius erratum
   ( lines 865, 874)**: equivalence between bounds on
   normalized optimal radii (`optAvgRadSq`, `optChebyshevRadSq`) and capacities, together with
   disproof showing the literal unnormalized `limsup` diverges to `⊤` for every real rate.

## Main declarations

- `Papers.arxiv_2211_04407.avgRadRateLowerBound`,
  `Papers.arxiv_2211_04407.blachmanFewLowerBound`,
  `Papers.arxiv_2211_04407.eliasBassalygoUpperBound`,
  `Papers.arxiv_2211_04407.largeListLimit`
- `Papers.arxiv_2211_04407.exists_expurgated_finiteCodebook_avgRad`
- `Papers.arxiv_2211_04407.exists_periodic_avgRadMultiplePacking_rate_ge`
- `Papers.arxiv_2211_04407.avgRadListDecodingCapacity_ge_lb_ppp`,
  `Papers.arxiv_2211_04407.listDecodingCapacity_ge_lb_ppp`,
  `Papers.arxiv_2211_04407.avgRadListDecodingCapacity_ge_minkowski`,
  `Papers.arxiv_2211_04407.avgRadListDecodingCapacity_ge_blachmanFew`,
  `Papers.arxiv_2211_04407.avgRadListDecodingCapacity_zero_eq_top`,
  `Papers.arxiv_2211_04407.listDecodingCapacity_zero_eq_top`
- `Papers.arxiv_2211_04407.exists_multiplePacking_rate_near_largeListCapacity`,
  `Papers.arxiv_2211_04407.exists_multiplePacking_rate_near_largeListCapacity_of_pos`,
  `Papers.arxiv_2211_04407.avgRadLargeListCapacity_eq`,
  `Papers.arxiv_2211_04407.largeListCapacity_eq`,
  `Papers.arxiv_2211_04407.avgRadLargeListCapacity_eq_largeListCapacity`
- `Papers.arxiv_2211_04407.le_optAvgRadSq_of_lt_avgRadListDecodingCapacity`,
  `Papers.arxiv_2211_04407.le_avgRadListDecodingCapacity_of_lt_optAvgRadSq`,
  `Papers.arxiv_2211_04407.le_optChebyshevRadSq_of_lt_listDecodingCapacity`,
  `Papers.arxiv_2211_04407.le_listDecodingCapacity_of_lt_optChebyshevRadSq`,
  `Papers.arxiv_2211_04407.optAvgRadSq_ge_ppp`,
  `Papers.arxiv_2211_04407.optChebyshevRadSq_le_eliasBassalygo`
- `Papers.arxiv_2211_04407.unnormalizedOptAvgRadSq`,
  `Papers.arxiv_2211_04407.unnormalizedOptChebyshevRadSq`,
  `Papers.arxiv_2211_04407.unnormalizedOptAvgRadSq_eq_top`,
  `Papers.arxiv_2211_04407.unnormalizedOptChebyshevRadSq_eq_top`

## Source correspondence

- `\eqref{eqn:compare-lb-ppp}`, `\eqref{eqn:lb-ppp}`, line 168 ($N \ge 0$):
  `avgRadRateLowerBound`, `avgRadListDecodingCapacity_ge_lb_ppp`, `listDecodingCapacity_ge_lb_ppp`,
  `avgRadListDecodingCapacity_zero_eq_top`, `listDecodingCapacity_zero_eq_top`
- `\eqref{eqn:compare-lb-bf-unbdd}`: `blachmanFewLowerBound`,
  `blachmanFewLowerBound_le_avgRadRateLowerBound`, `avgRadListDecodingCapacity_ge_blachmanFew`
- `\eqref{eqn:compare-eb-unbdd}`: `eliasBassalygoUpperBound`,
  `avgRadRateLowerBound_lt_eliasBassalygoUpperBound`
-  item (1) & `\eqref{eqn:compare-ld-cap-unbdd}`:
  `exists_L_avgRadRateLowerBound_ge`, `exists_multiplePacking_rate_near_largeListCapacity`,
  `exists_multiplePacking_rate_near_largeListCapacity_of_pos`, `largeListCapacity_eq`
-  &  item (2):
  `tendsto_avgRadListDecodingCapacity_largeList`, `avgRadLargeListCapacity_eq`,
  `avgRadLargeListCapacity_eq_largeListCapacity`
-  & :
  `exists_expurgated_finiteCodebook_avgRad`
-  (`unbdd.tex`): `exists_periodic_avgRadMultiplePacking_rate_ge`
- Line 1244 (Minkowski bound at $L = 2$): `avgRadListDecodingCapacity_ge_minkowski`
- Line 888 &  (Erratum):
  `le_optAvgRadSq_of_lt_avgRadListDecodingCapacity`,
  `le_avgRadListDecodingCapacity_of_lt_optAvgRadSq`,
  `le_optChebyshevRadSq_of_lt_listDecodingCapacity`,
  `le_listDecodingCapacity_of_lt_optChebyshevRadSq`,
  `unnormalizedOptAvgRadSq_eq_top`, `unnormalizedOptChebyshevRadSq_eq_top`

## Formalization Notes

-  (line 1259) writes "minimum average squared radius at least
  $\sqrt{nN}$", whereas the proof (, `\eqref{eqn:avg-rad-bd}`) and
  `unbdd.tex` require squared radius $> nN$ (`exists_expurgated_finiteCodebook_avgRad` proves
  `n * N < finsetAvgRadSq S`).
-  (lines 865, 874) omits the $1/n$ blocklength
  normalization inside $\overline{\mathrm{rad}}_L^2(R)$ and $\mathrm{rad}_L^2(R)$, causing both
  unnormalized `limsup` quantities to equal `⊤` for every real rate $R$
  (`unnormalizedOptAvgRadSq_eq_top`, `unnormalizedOptChebyshevRadSq_eq_top`); dividing by $n$
  (`optAvgRadSq`, `optChebyshevRadSq`) restores the equivalence stated on line 888. Documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Rate-Bound Expressions and Analytical Comparisons -/

section RateExpressions

/-- The infinite-constellation average-radius lower bound (`\eqref{eqn:lb-ppp}`,
`\eqref{eqn:compare-lb-ppp}`):
$$R_{\mathrm{PPP}}(L, N) = \frac{1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL} -
  \frac{1}{2(L - 1)}\ln L.$$ -/
def avgRadRateLowerBound (L : ℕ) (N : ℝ) : ℝ :=
  2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) -
    (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ)

/-- Definitional unfolding of `avgRadRateLowerBound`. -/
theorem avgRadRateLowerBound_def (L : ℕ) (N : ℝ) :
    avgRadRateLowerBound L N =
      2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) -
        (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) := by rfl

/-- The Blachman–Few unbounded lower bound (`\eqref{eqn:compare-lb-bf-unbdd}`):
$$\frac{1}{2}\ln\frac{L - 1}{4\pi\mathrm{e}NL}.$$ -/
def blachmanFewLowerBound (L : ℕ) (N : ℝ) : ℝ :=
  2⁻¹ * Real.log ((L - 1 : ℝ) / (4 * Real.pi * Real.exp 1 * N * L))

/-- Definitional unfolding of `blachmanFewLowerBound`. -/
theorem blachmanFewLowerBound_def (L : ℕ) (N : ℝ) :
    blachmanFewLowerBound L N =
      2⁻¹ * Real.log ((L - 1 : ℝ) / (4 * Real.pi * Real.exp 1 * N * L)) := by rfl

/-- The Elias–Bassalygo unbounded upper bound (`\eqref{eqn:compare-eb-unbdd}`):
$$\frac{1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL}.$$ -/
def eliasBassalygoUpperBound (L : ℕ) (N : ℝ) : ℝ :=
  2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L))

/-- Definitional unfolding of `eliasBassalygoUpperBound`. -/
theorem eliasBassalygoUpperBound_def (L : ℕ) (N : ℝ) :
    eliasBassalygoUpperBound L N =
      2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) := by rfl

/-- The large-$L$ list-decoding capacity expression (`\eqref{eqn:compare-ld-cap-unbdd}`):
$$\frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N}.$$ -/
def largeListLimit (N : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 / (2 * Real.pi * Real.exp 1 * N))

/-- Definitional unfolding of `largeListLimit`. -/
theorem largeListLimit_def (N : ℝ) :
    largeListLimit N = 2⁻¹ * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) := by rfl

/-- Relation between the error exponent `avgRadExponent L N K` and `avgRadRateLowerBound L N`:
for $L \ge 2$,
$$E(K) = (L - 1)\,R_{\mathrm{PPP}}(L, N) + (L - 1)\ln(2K).$$ -/
theorem avgRadExponent_eq_avgRadRateLowerBound {L : ℕ} (hL : 2 ≤ L) (N K : ℝ) :
    avgRadExponent L N K =
      ((L : ℝ) - 1) * avgRadRateLowerBound L N + ((L : ℝ) - 1) * Real.log (2 * K) := by
  have hL1 : 1 ≤ L := by omega
  have hL_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub hL1, Nat.cast_one]
  have hL1_ne : (L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  rw [avgRadExponent_def, avgRadRateLowerBound_def, hL_cast]
  field_simp [hL1_ne]

/-- Decomposition of `avgRadRateLowerBound L N` relative to `largeListLimit N` for $L \ge 2$ and
$N > 0$. -/
theorem avgRadRateLowerBound_eq_largeListLimit_sub {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    avgRadRateLowerBound L N =
      largeListLimit N - 2⁻¹ * Real.log ((L : ℝ) / ((L : ℝ) - 1)) -
        (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have h1 : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) =
      (1 / (2 * Real.pi * Real.exp 1 * N)) / ((L : ℝ) / ((L : ℝ) - 1)) := by
    field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hN.ne', hL_pos.ne', hL1_pos.ne']
  rw [avgRadRateLowerBound_def, largeListLimit_def, h1,
    Real.log_div (by positivity) (div_pos hL_pos hL1_pos).ne']
  ring

/-- `L ≤ 2 ^ (L - 1)` for all $L \ge 2$. -/
private lemma nat_le_two_pow_sub_one {L : ℕ} (hL : 2 ≤ L) : L ≤ 2 ^ (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    have h2 : k + 1 ≤ 2 * k := by omega
    calc k + 1 ≤ 2 * k := h2
      _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((k - 1) + 1) := (pow_succ' 2 (k - 1)).symm
      _ = 2 ^ k := by rw [h1]

/-- Dominance of `avgRadRateLowerBound` over `blachmanFewLowerBound`
(`\eqref{eqn:compare-lb-ppp}` vs `\eqref{eqn:compare-lb-bf-unbdd}`): for all $L \ge 2$ and
$N > 0$,
$$\frac{1}{2}\ln\frac{L - 1}{4\pi\mathrm{e}NL} \le
  \frac{1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL} - \frac{1}{2(L - 1)}\ln L.$$ -/
theorem blachmanFewLowerBound_le_avgRadRateLowerBound {L : ℕ} (hL : 2 ≤ L) {N : ℝ}
    (hN : 0 < N) :
    blachmanFewLowerBound L N ≤ avgRadRateLowerBound L N := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hratio : (L - 1 : ℝ) / (4 * Real.pi * Real.exp 1 * N * L) =
      ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)) / 2 := by
    ring
  rw [blachmanFewLowerBound_def, avgRadRateLowerBound_def, hratio,
    Real.log_div (by positivity) two_ne_zero]
  have hpow_le : (L : ℝ) ≤ (2 : ℝ) ^ (L - 1) := by exact_mod_cast nat_le_two_pow_sub_one hL
  have hlog_le : Real.log (L : ℝ) ≤ ((L : ℝ) - 1) * Real.log 2 := by
    have h1 := Real.log_le_log hL_pos hpow_le
    rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at h1
    exact h1
  have hdiv_le : (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) ≤ 2⁻¹ * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (inv_nonneg.mpr (by positivity : 0 ≤ 2 * ((L : ℝ) - 1)))
    have hid : (2 * ((L : ℝ) - 1))⁻¹ * (((L : ℝ) - 1) * Real.log 2) = 2⁻¹ * Real.log 2 := by
      field_simp [hL1_pos.ne']
    exact hmul.trans_eq hid
  linarith

/-- Strict comparison `avgRadRateLowerBound L N < eliasBassalygoUpperBound L N` for all
$L \ge 2$ and $N > 0$. -/
theorem avgRadRateLowerBound_lt_eliasBassalygoUpperBound {L : ℕ} (hL : 2 ≤ L) (N : ℝ) :
    avgRadRateLowerBound L N < eliasBassalygoUpperBound L N := by
  have hL_gt1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL_gt1
  have hden_pos : 0 < 2 * ((L : ℝ) - 1) := by linarith
  have hpen_pos : 0 < (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) :=
    mul_pos (inv_pos.mpr hden_pos) hlog_pos
  rw [avgRadRateLowerBound_def, eliasBassalygoUpperBound_def]
  linarith

/-- Strict comparison `eliasBassalygoUpperBound L N < largeListLimit N` for $L \ge 2$ and
$N > 0$. -/
theorem eliasBassalygoUpperBound_lt_largeListLimit {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    eliasBassalygoUpperBound L N < largeListLimit N := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have harg : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) <
      1 / (2 * Real.pi * Real.exp 1 * N) := by
    have h1 : (L - 1 : ℝ) / L < 1 := (div_lt_one hL_pos).mpr (by linarith)
    calc (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L)
      _ = (1 / (2 * Real.pi * Real.exp 1 * N)) * ((L - 1 : ℝ) / L) := by ring
      _ < (1 / (2 * Real.pi * Real.exp 1 * N)) * 1 :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 1 / (2 * Real.pi * Real.exp 1 * N) := mul_one _
  have hlog := Real.log_lt_log (by positivity) harg
  rw [eliasBassalygoUpperBound_def, largeListLimit_def]
  linarith

/-- Minkowski specialization at $L = 2$ (line 1244):
`avgRadRateLowerBound 2 N = 2⁻¹ * Real.log (1 / (8 * Real.pi * Real.exp 1 * N))`. -/
theorem avgRadRateLowerBound_two {N : ℝ} (hN : 0 < N) :
    avgRadRateLowerBound 2 N = 2⁻¹ * Real.log (1 / (8 * Real.pi * Real.exp 1 * N)) := by
  rw [avgRadRateLowerBound_def]
  have hid : ((2 : ℕ) - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * (2 : ℕ)) =
      1 / (4 * Real.pi * Real.exp 1 * N) := by
    norm_num
    ring
  have h21 : 2 * (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  have hcomb : 1 / (8 * Real.pi * Real.exp 1 * N) = (1 / (4 * Real.pi * Real.exp 1 * N)) / 2 := by
    ring
  rw [hid, h21, hcomb, Real.log_div (by positivity) two_ne_zero]
  norm_num
  ring

/-- Antitonicity of `avgRadRateLowerBound L` on $(0, \infty)$: larger $N$ lowers the rate bound. -/
theorem avgRadRateLowerBound_antitone_right {L : ℕ} (hL : 2 ≤ L) {N₁ N₂ : ℝ} (hN₁ : 0 < N₁)
    (hN : N₁ ≤ N₂) :
    avgRadRateLowerBound L N₂ ≤ avgRadRateLowerBound L N₁ := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hN₂ : 0 < N₂ := hN₁.trans_le hN
  have hdiv : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N₂ * L) ≤
      (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N₁ * L) := by
    refine div_le_div_of_nonneg_left hL1_pos.le (by positivity) ?_
    have hmul : 2 * Real.pi * Real.exp 1 * N₁ ≤ 2 * Real.pi * Real.exp 1 * N₂ :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    exact mul_le_mul_of_nonneg_right hmul hL_pos.le
  have hlog := Real.log_le_log (by positivity) hdiv
  rw [avgRadRateLowerBound_def, avgRadRateLowerBound_def]
  linarith

/-- Continuity of `avgRadRateLowerBound L` at every $N > 0$. -/
theorem continuousAt_avgRadRateLowerBound {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    ContinuousAt (avgRadRateLowerBound L) N := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have harg_ne : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) ≠ 0 := by positivity
  have hden_ne : 2 * Real.pi * Real.exp 1 * N * L ≠ 0 := by positivity
  have hinner : ContinuousAt (fun x : ℝ ↦ (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * x * L)) N :=
    ContinuousAt.div continuousAt_const
      (((continuousAt_const.mul continuousAt_id).mul continuousAt_const)) hden_ne
  exact ((hinner.log harg_ne).const_mul (2⁻¹ : ℝ)).sub continuousAt_const

end RateExpressions

/-! ### 2. Finite-Codebook Existence -/

section FiniteCodebook

/-- **Finite-codebook existence**:
for every $L \ge 2$, $N > 0$, $K > 0$, and $\varepsilon > 0$, for all sufficiently large
blocklengths $n \ge n_0$, there exists a finite codebook $C_0 \subseteq [-K, K]^n$ whose every
$L$-subset $S \subseteq C_0$ has average squared radius $\overline{\mathrm{rad}}^2(S) > nN$ and
whose normalized logarithmic density satisfies
$$\frac{1}{n}\ln\frac{|C_0|}{(2K)^n} \ge R_{\mathrm{PPP}}(L, N) - \varepsilon.$$ -/
theorem exists_expurgated_finiteCodebook_avgRad {L : ℕ} (hL : 2 ≤ L) {N K ε : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ C₀ : Finset (EuclideanSpace ℝ (Fin n)),
        (C₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ scaledCube n K ∧
          C₀.Nonempty ∧
          avgRadRateLowerBound L N - ε ≤ (n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * K) ^ n) ∧
          ∀ S : Finset (EuclideanSpace ℝ (Fin n)),
            (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ (C₀ : Set (EuclideanSpace ℝ (Fin n))) →
              S.card = L → (n : ℝ) * N < finsetAvgRadSq S := by
  have hL1 : 1 ≤ L := by omega
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  by_cases hE : avgRadRateLowerBound L N + Real.log (2 * K) ≤ 0
  · refine ⟨1, le_rfl, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨{0}, ?_, Finset.singleton_nonempty 0, ?_, fun S hS hScard ↦ ?_⟩
    · intro x hx
      rw [Finset.coe_singleton, mem_singleton_iff] at hx
      subst hx
      rw [mem_scaledCube]
      intro _
      simp only [PiLp.zero_apply, mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · have h2K_pos : 0 < (2 * K) ^ n := pow_pos (by linarith) n
      have hcard_one : (({0} : Finset (EuclideanSpace ℝ (Fin n))).card : ℝ) = 1 := by simp
      rw [hcard_one, one_div, Real.log_inv, Real.log_pow]
      have hneg : (n : ℝ)⁻¹ * -((n : ℝ) * Real.log (2 * K)) = -Real.log (2 * K) := by
        field_simp [hn_pos.ne']
      rw [hneg]
      linarith
    · exfalso
      have hsub_fin : S ⊆ ({0} : Finset (EuclideanSpace ℝ (Fin n))) :=
        Finset.coe_subset.mp (by simpa using hS)
      have hcard_le := Finset.card_le_card hsub_fin
      simp only [Finset.card_singleton] at hcard_le
      omega
  · push Not at hE
    let c : ℝ := ((Nat.factorial L : ℝ) / 3) ^ (((L : ℝ) - 1)⁻¹)
    have hc_pos : 0 < c := by positivity
    have hc_pow : c ^ (((L : ℝ) - 1)) = (Nat.factorial L : ℝ) / 3 := by
      dsimp only [c]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hL1_pos.ne', Real.rpow_one]
    let R := avgRadRateLowerBound L N
    let base : ℝ := (2 * K) * Real.exp R
    have hbase_gt1 : 1 < base := by
      have hpos_sum : 0 < R + Real.log (2 * K) := hE
      have hexp := Real.one_lt_exp_iff.mpr hpos_sum
      calc 1 < Real.exp (R + Real.log (2 * K)) := hexp
        _ = Real.exp R * Real.exp (Real.log (2 * K)) := Real.exp_add _ _
        _ = (2 * K) * Real.exp R := by rw [Real.exp_log (by linarith), mul_comm]
    have htend_base : Tendsto (fun n : ℕ ↦ c * base ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hbase_gt1).const_mul_atTop hc_pos
    have htend_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (c / 6)) atTop (𝓝 0) := by
      simpa [div_eq_inv_mul, mul_comm] using
        (tendsto_const_nhds (x := Real.log (c / 6))).div_atTop tendsto_natCast_atTop_atTop
    have hev1 : ∀ᶠ n : ℕ in atTop, 3 ≤ c * base ^ n := (tendsto_atTop.mp htend_base) 3
    have hev2 : ∀ᶠ n : ℕ in atTop, -ε ≤ (n : ℝ)⁻¹ * Real.log (c / 6) :=
      ((tendsto_order.mp htend_inv).1 (-ε) (by linarith)).mono fun _ h ↦ h.le
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hev1.and hev2))
    refine ⟨n₀, (hn₀ n₀ le_rfl).1, fun n hn ↦ ?_⟩
    obtain ⟨hn1, hX_ge3, hinv_ge⟩ := hn₀ n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let X : ℝ := c * base ^ n
    let M : ℕ := Nat.floor X
    have hM_ge2 : 2 ≤ M := by
      have h2_le_X : (2 : ℝ) ≤ X := by dsimp [X]; linarith
      exact Nat.le_floor h2_le_X
    have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le (by dsimp [X]; linarith)
    let μ := uniformScaledCubeMeasure n K
    have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformScaledCubeMeasure hK
    have : NullSingletonClass μ := nullSingletonClass_uniformScaledCubeMeasure hn1 K
    let p₀ : ℝ := Real.exp (-(n : ℝ) * avgRadExponent L N K)
    have hp₀_nn : 0 ≤ p₀ := (Real.exp_pos _).le
    have hprob : (Measure.pi (fun _ : Fin L ↦ μ)
        {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * N}).toReal ≤ p₀ := by
      have hbd := measure_pi_listAvgRadSq_le_exp_bound hn1 hL hK hN
      exact ENNReal.toReal_le_of_le_ofReal hp₀_nn hbd
    have hbound : (M : ℝ) ^ L / (Nat.factorial L : ℝ) * p₀ < (M : ℝ) / 2 := by
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have hML_eq : (M : ℝ) ^ L = (M : ℝ) * (M : ℝ) ^ (L - 1) := by
        have : L = 1 + (L - 1) := by omega
        conv_lhs => rw [this, pow_add, pow_one]
      have hM_pow : (M : ℝ) ^ (L - 1) ≤ X ^ ((L : ℝ) - 1) := by
        rw [← Real.rpow_natCast (M : ℝ) (L - 1), Nat.cast_sub hL1, Nat.cast_one]
        exact Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_X hL1_pos.le
      have hX_pow : X ^ ((L : ℝ) - 1) =
          ((Nat.factorial L : ℝ) / 3) * Real.exp ((n : ℝ) * avgRadExponent L N K) := by
        dsimp only [X]
        rw [Real.mul_rpow hc_pos.le (pow_pos (by positivity) n).le, hc_pow,
          ← Real.rpow_natCast base n, ← Real.rpow_mul (by positivity)]
        have hbase_exp : base = Real.exp (R + Real.log (2 * K)) := by
          dsimp only [base]
          rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]
        rw [hbase_exp, ← Real.exp_mul, avgRadExponent_eq_avgRadRateLowerBound hL N K]
        congr 2
        dsimp only [R]
        ring
      have hprod_le : (M : ℝ) ^ (L - 1) / (Nat.factorial L : ℝ) * p₀ ≤ 1 / 3 := by
        have h1 : (M : ℝ) ^ (L - 1) * p₀ ≤
            ((Nat.factorial L : ℝ) / 3) *
              (Real.exp ((n : ℝ) * avgRadExponent L N K) * p₀) := by
          calc (M : ℝ) ^ (L - 1) * p₀
            _ ≤ X ^ ((L : ℝ) - 1) * p₀ := mul_le_mul_of_nonneg_right hM_pow hp₀_nn
            _ = _ := by rw [hX_pow, mul_assoc]
        have hexp_cancel : Real.exp ((n : ℝ) * avgRadExponent L N K) * p₀ = 1 := by
          dsimp only [p₀]
          rw [← Real.exp_add]
          have : (n : ℝ) * avgRadExponent L N K + -(n : ℝ) * avgRadExponent L N K = 0 := by ring
          rw [this, Real.exp_zero]
        rw [hexp_cancel, mul_one] at h1
        have hfac_pos : (0 : ℝ) < Nat.factorial L := by positivity
        calc (M : ℝ) ^ (L - 1) / (Nat.factorial L : ℝ) * p₀
          _ = ((M : ℝ) ^ (L - 1) * p₀) / (Nat.factorial L : ℝ) := by ring
          _ ≤ ((Nat.factorial L : ℝ) / 3) / (Nat.factorial L : ℝ) :=
              div_le_div_of_nonneg_right h1 hfac_pos.le
          _ = 1 / 3 := by field_simp [hfac_pos.ne']
      calc (M : ℝ) ^ L / (Nat.factorial L : ℝ) * p₀
        _ = (M : ℝ) * ((M : ℝ) ^ (L - 1) / (Nat.factorial L : ℝ) * p₀) := by
            rw [hML_eq]; ring
        _ ≤ (M : ℝ) * (1 / 3) := mul_le_mul_of_nonneg_left hprod_le hM_pos.le
        _ < (M : ℝ) / 2 := by linarith
    obtain ⟨C₀, hC₀_sub, hC₀_M, hC₀_rad⟩ := exists_expurgated_finiteCodebook hL
      hp₀_nn μ (uniformScaledCubeMeasure_compl_eq_zero n K) hprob hbound
    have hC₀_ne : C₀.Nonempty := Finset.card_pos.mp (by omega)
    have hX_div6 : X / 6 ≤ C₀.card := by
      have h1 : X - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one X]
      have h2 : X / 3 ≤ X - 1 := by dsimp [X]; linarith
      have h3 : (M : ℝ) ≤ 2 * (C₀.card : ℝ) := by exact_mod_cast hC₀_M
      linarith
    have hrate_ge : R - ε ≤ (n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * K) ^ n) := by
      have hC_ge : (c / 6) * Real.exp ((n : ℝ) * R) ≤ (C₀.card : ℝ) / (2 * K) ^ n := by
        have h2Kn_pos : 0 < (2 * K) ^ n := pow_pos (by linarith) n
        rw [le_div_iff₀ h2Kn_pos]
        have hid : (c / 6) * Real.exp ((n : ℝ) * R) * (2 * K) ^ n = X / 6 := by
          dsimp only [X, base]
          calc (c / 6) * Real.exp ((n : ℝ) * R) * (2 * K) ^ n
            _ = c * (Real.exp R) ^ n * (2 * K) ^ n / 6 := by rw [Real.exp_nat_mul]; ring
            _ = c * (2 * K * Real.exp R) ^ n / 6 := by rw [mul_assoc c, ← mul_pow]; ring
        exact hid ▸ hX_div6
      have hlog := Real.log_le_log (by positivity) hC_ge
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
      have hlhs : (n : ℝ)⁻¹ * (Real.log (c / 6) + (n : ℝ) * R) =
          (n : ℝ)⁻¹ * Real.log (c / 6) + R := by
        field_simp [hn_pos.ne']
      rw [hlhs] at hmul
      linarith
    exact ⟨C₀, hC₀_sub, hC₀_ne, hrate_ge, hC₀_rad⟩

end FiniteCodebook

/-! ### 3. Infinite Constellation Lower Bound -/

section InfiniteConstellationLB

/-- **Periodic infinite-constellation construction (, `unbdd.tex`)**:
for any $L \ge 2$, $N > 0$, and $\varepsilon > 0$, for all sufficiently large blocklengths $n$,
there exists a periodic $(N, L - 1)$-average-radius (and hence standard $(N, L - 1)$) multiple
packing $C \subseteq \mathbb{R}^n$ satisfying
$$R(C) \ge R_{\mathrm{PPP}}(L, N) - \varepsilon.$$ -/
theorem exists_periodic_avgRadMultiplePacking_rate_ge {L : ℕ} (hL : 2 ≤ L) {N ε : ℝ}
    (hN : 0 < N) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
        IsAvgRadMultiplePacking n N L C ∧
          IsMultiplePacking n N L C ∧
          ((avgRadRateLowerBound L N - ε : ℝ) : EReal) ≤ cubePackingRate n C := by
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hcont := continuousAt_avgRadRateLowerBound hL hN
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont (ε / 3) (by positivity)
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hN'_rate : avgRadRateLowerBound L N - ε / 3 ≤ avgRadRateLowerBound L (N + δ) := by
    have hdist : dist (N + δ) N < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact half_lt_self hδ₀_pos
    have h1 := hδ₀ hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  let N' : ℝ := N + δ
  have hN'_pos : 0 < N' := add_pos hN hδ_pos
  let c : ℝ := ((Nat.factorial L : ℝ) / 3) ^ (((L : ℝ) - 1)⁻¹)
  have hc_pos : 0 < c := by positivity
  have hc_pow : c ^ (((L : ℝ) - 1)) = (Nat.factorial L : ℝ) / 3 := by
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hL1_pos.ne', Real.rpow_one]
  let R' : ℝ := avgRadRateLowerBound L N'
  have hsep_tend : Tendsto (fun n : ℕ ↦
      4 * ((L : ℝ) - 1) / (L : ℝ) ^ 2 * (n : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop |>.const_mul_atTop (by positivity)
  have hev_sep : ∀ᶠ n : ℕ in atTop,
      N' ≤ 4 * ((L : ℝ) - 1) / (L : ℝ) ^ 2 * (n : ℝ) ^ (1 / 5 : ℝ) :=
    (tendsto_atTop.mp hsep_tend) N'
  have hbase_tend : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ 2 * Real.exp R') atTop atTop :=
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      zero_lt_two).atTop_mul_const (Real.exp_pos R')
  have hev_base : ∀ᶠ n : ℕ in atTop, 2 ≤ 2 * (n : ℝ) ^ 2 * Real.exp R' :=
    (tendsto_atTop.mp hbase_tend) 2
  have hgap_tend : Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ) ^ (-(7 / 5 : ℝ)))) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 5 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 5)).comp tendsto_natCast_atTop_atTop
    have hadd1 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) ^ (-(7 / 5 : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hpow0
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hadd1
    simpa [Function.comp_def, Real.log_one] using h1
  have hev_gap : ∀ᶠ n : ℕ in atTop, Real.log (1 + (n : ℝ) ^ (-(7 / 5 : ℝ))) ≤ ε / 3 :=
    ((tendsto_order.mp hgap_tend).2 (ε / 3) (by positivity)).mono fun _ h ↦ h.le
  have hc_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (c / 6)) atTop (𝓝 0) := by
    simpa [div_eq_inv_mul, mul_comm] using
      (tendsto_const_nhds (x := Real.log (c / 6))).div_atTop tendsto_natCast_atTop_atTop
  have hev_c : ∀ᶠ n : ℕ in atTop, -(ε / 3) ≤ (n : ℝ)⁻¹ * Real.log (c / 6) :=
    ((tendsto_order.mp hc_tend).1 (-(ε / 3)) (by linarith)).mono fun _ h ↦ h.le
  have hev_pow3 : ∀ᶠ n : ℕ in atTop, 3 ≤ c * (2 : ℝ) ^ n :=
    (tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hc_pos)) 3
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hev_sep.and (hev_base.and (hev_gap.and (hev_c.and hev_pow3)))))
  refine ⟨n₀, (hn₀ n₀ le_rfl).1, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hsep_n, hbase_n, hgap_n, hc_n, hpow3_n⟩ := hn₀ n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let K : ℝ := (n : ℝ) ^ 2
  let W : ℝ := (n : ℝ) ^ (3 / 5 : ℝ)
  have hK_pos : 0 < K := sq_pos_of_pos hn_pos
  have hW_pos : 0 < W := Real.rpow_pos_of_pos hn_pos _
  let base : ℝ := (2 * K) * Real.exp R'
  let X : ℝ := c * base ^ n
  have hbase_ge2 : 2 ≤ base := hbase_n
  have hX_ge3 : 3 ≤ X := by
    have hpow_le : (2 : ℝ) ^ n ≤ base ^ n := pow_le_pow_left₀ (by norm_num) hbase_ge2 n
    exact hpow3_n.trans (mul_le_mul_of_nonneg_left hpow_le hc_pos.le)
  let M : ℕ := Nat.floor X
  have hM_ge2 : 2 ≤ M := by
    have h2_le_X : (2 : ℝ) ≤ X := by linarith
    exact Nat.le_floor h2_le_X
  have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le (by linarith)
  let μ := uniformScaledCubeMeasure n K
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformScaledCubeMeasure hK_pos
  have : NullSingletonClass μ := nullSingletonClass_uniformScaledCubeMeasure hn1 K
  let p₀ : ℝ := Real.exp (-(n : ℝ) * avgRadExponent L N' K)
  have hp₀_nn : 0 ≤ p₀ := (Real.exp_pos _).le
  have hprob : (Measure.pi (fun _ : Fin L ↦ μ)
      {x : Fin L → EuclideanSpace ℝ (Fin n) | listAvgRadSq x ≤ (n : ℝ) * N'}).toReal ≤ p₀ :=
    ENNReal.toReal_le_of_le_ofReal hp₀_nn
      (measure_pi_listAvgRadSq_le_exp_bound hn1 hL hK_pos hN'_pos)
  have hbound : (M : ℝ) ^ L / (Nat.factorial L : ℝ) * p₀ < (M : ℝ) / 2 := by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hML_eq : (M : ℝ) ^ L = (M : ℝ) * (M : ℝ) ^ (L - 1) := by
      have : L = 1 + (L - 1) := by omega
      conv_lhs => rw [this, pow_add, pow_one]
    have hM_pow : (M : ℝ) ^ (L - 1) ≤ X ^ ((L : ℝ) - 1) := by
      rw [← Real.rpow_natCast (M : ℝ) (L - 1), Nat.cast_sub hL1, Nat.cast_one]
      exact Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_X hL1_pos.le
    have hX_pow : X ^ ((L : ℝ) - 1) =
        ((Nat.factorial L : ℝ) / 3) * Real.exp ((n : ℝ) * avgRadExponent L N' K) := by
      dsimp only [X]
      rw [Real.mul_rpow hc_pos.le (pow_pos (by positivity) n).le, hc_pow,
        ← Real.rpow_natCast base n, ← Real.rpow_mul (by positivity)]
      have hbase_exp : base = Real.exp (R' + Real.log (2 * K)) := by
        dsimp only [base]
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]
      rw [hbase_exp, ← Real.exp_mul, avgRadExponent_eq_avgRadRateLowerBound hL N' K]
      congr 2
      dsimp only [R']
      ring
    have hprod_le : (M : ℝ) ^ (L - 1) / (Nat.factorial L : ℝ) * p₀ ≤ 1 / 3 := by
      have h1 : (M : ℝ) ^ (L - 1) * p₀ ≤
          ((Nat.factorial L : ℝ) / 3) *
            (Real.exp ((n : ℝ) * avgRadExponent L N' K) * p₀) := by
        calc (M : ℝ) ^ (L - 1) * p₀
          _ ≤ X ^ ((L : ℝ) - 1) * p₀ := mul_le_mul_of_nonneg_right hM_pow hp₀_nn
          _ = _ := by rw [hX_pow, mul_assoc]
      have hexp_cancel : Real.exp ((n : ℝ) * avgRadExponent L N' K) * p₀ = 1 := by
        dsimp only [p₀]
        rw [← Real.exp_add]
        have : (n : ℝ) * avgRadExponent L N' K + -(n : ℝ) * avgRadExponent L N' K = 0 := by ring
        rw [this, Real.exp_zero]
      rw [hexp_cancel, mul_one] at h1
      have hfac_pos : (0 : ℝ) < Nat.factorial L := by positivity
      calc (M : ℝ) ^ (L - 1) / (Nat.factorial L : ℝ) * p₀
        _ = ((M : ℝ) ^ (L - 1) * p₀) / (Nat.factorial L : ℝ) := by ring
        _ ≤ ((Nat.factorial L : ℝ) / 3) / (Nat.factorial L : ℝ) :=
            div_le_div_of_nonneg_right h1 hfac_pos.le
        _ = 1 / 3 := by field_simp [hfac_pos.ne']
    calc (M : ℝ) ^ L / (Nat.factorial L : ℝ) * p₀
      _ = (M : ℝ) * ((M : ℝ) ^ (L - 1) / (Nat.factorial L : ℝ) * p₀) := by
          rw [hML_eq]; ring
      _ ≤ (M : ℝ) * (1 / 3) := mul_le_mul_of_nonneg_left hprod_le hM_pos.le
      _ < (M : ℝ) / 2 := by linarith
  obtain ⟨C₀, hC₀_sub, hC₀_M, hC₀_rad⟩ := exists_expurgated_finiteCodebook hL
    hp₀_nn μ (uniformScaledCubeMeasure_compl_eq_zero n K) hprob hbound
  have hC₀_ne : C₀.Nonempty := Finset.card_pos.mp (by omega)
  let C_inf : Set (EuclideanSpace ℝ (Fin n)) := periodicTiling K W (C₀ : Set _)
  have hsep_tiling : (n : ℝ) * N + (n : ℝ) * δ ≤ 4 * ((L : ℝ) - 1) / (L : ℝ) ^ 2 * W ^ 2 := by
    have hW_sq : W ^ 2 = (n : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by
      dsimp only [W]
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]
      have hsum : (3 / 5 : ℝ) * 2 = 1 + 1 / 5 := by norm_num
      rw [hsum, Real.rpow_add hn_pos, Real.rpow_one]
    rw [hW_sq]
    have hmul := mul_le_mul_of_nonneg_left hsep_n hn_pos.le
    calc (n : ℝ) * N + (n : ℝ) * δ = (n : ℝ) * N' := by dsimp [N']; ring
      _ ≤ (n : ℝ) * (4 * ((L : ℝ) - 1) / (L : ℝ) ^ 2 * (n : ℝ) ^ (1 / 5 : ℝ)) := hmul
      _ = 4 * ((L : ℝ) - 1) / (L : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) := by ring
  have havg_C₀ : ∀ S : Finset (EuclideanSpace ℝ (Fin n)),
      (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ (C₀ : Set _) → S.card = L →
        (n : ℝ) * N + (n : ℝ) * δ ≤ finsetAvgRadSq S := fun S hS hScard ↦ by
    have hid : (n : ℝ) * N + (n : ℝ) * δ = (n : ℝ) * N' := by dsimp [N']; ring
    exact hid ▸ (hC₀_rad S hS hScard).le
  have hpack_avg : IsAvgRadMultiplePacking n N L C_inf :=
    isAvgRadMultiplePacking_periodicTiling hL hN.le (mul_pos hn_pos hδ_pos) hK_pos hW_pos
      hC₀_sub havg_C₀ hsep_tiling
  have hpack_std : IsMultiplePacking n N L C_inf :=
    hpack_avg.isMultiplePacking hL1 hN.le
  obtain ⟨_, hrate_eq⟩ := cubePackingRate_periodicTiling hn1 hK_pos hW_pos hC₀_ne hC₀_sub
  have hratio_eq : (K + W) / K = 1 + (n : ℝ) ^ (-(7 / 5 : ℝ)) := by
    dsimp only [K, W]
    have h1 : (n : ℝ) ^ (3 / 5 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(7 / 5 : ℝ)) := by
      rw [← Real.rpow_two (n : ℝ), ← Real.rpow_sub hn_pos]
      congr 1
      norm_num
    rw [add_div, div_self hK_pos.ne', h1]
  have hX_div6 : X / 6 ≤ C₀.card := by
    have h1 : X - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one X]
    have h2 : X / 3 ≤ X - 1 := by linarith
    have h3 : (M : ℝ) ≤ 2 * (C₀.card : ℝ) := by exact_mod_cast hC₀_M
    linarith
  have hfin_rate_ge : R' - ε / 3 ≤ (n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * K) ^ n) := by
    have hC_ge : (c / 6) * Real.exp ((n : ℝ) * R') ≤ (C₀.card : ℝ) / (2 * K) ^ n := by
      have h2Kn_pos : 0 < (2 * K) ^ n := pow_pos (by linarith) n
      rw [le_div_iff₀ h2Kn_pos]
      have hid : (c / 6) * Real.exp ((n : ℝ) * R') * (2 * K) ^ n = X / 6 := by
        dsimp only [X, base]
        calc (c / 6) * Real.exp ((n : ℝ) * R') * (2 * K) ^ n
          _ = c * (Real.exp R') ^ n * (2 * K) ^ n / 6 := by rw [Real.exp_nat_mul]; ring
          _ = c * (2 * K * Real.exp R') ^ n / 6 := by rw [mul_assoc c, ← mul_pow]; ring
      exact hid ▸ hX_div6
    have hlog := Real.log_le_log (by positivity) hC_ge
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    have hlhs : (n : ℝ)⁻¹ * (Real.log (c / 6) + (n : ℝ) * R') =
        (n : ℝ)⁻¹ * Real.log (c / 6) + R' := by
      field_simp [hn_pos.ne']
    rw [hlhs] at hmul
    linarith
  have htotal_rate : avgRadRateLowerBound L N - ε ≤
      (n : ℝ)⁻¹ * Real.log ((C₀.card : ℝ) / (2 * K) ^ n) - Real.log ((K + W) / K) := by
    rw [hratio_eq]
    linarith
  refine ⟨C_inf, hpack_avg, hpack_std, ?_⟩
  rw [hrate_eq, EReal.coe_le_coe_iff]
  exact htotal_rate

/-- **Main Lower Bound (, `\eqref{eqn:lb-ppp}`,
`\eqref{eqn:compare-lb-ppp}`)**: for every $N > 0$ and $L \ge 2$,
$$\overline{C}_{L-1}(N) \ge \frac{1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL} -
  \frac{1}{2(L - 1)}\ln L.$$ -/
theorem avgRadListDecodingCapacity_ge_lb_ppp {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L) :
    ((avgRadRateLowerBound L N : ℝ) : EReal) ≤ avgRadListDecodingCapacity N L := by
  have hall_eps : ∀ ε : ℝ, 0 < ε →
      ((avgRadRateLowerBound L N - ε : ℝ) : EReal) ≤ avgRadListDecodingCapacity N L := by
    intro ε hε
    obtain ⟨n₀, _, hn₀⟩ := exists_periodic_avgRadMultiplePacking_rate_ge hL hN hε
    rw [avgRadListDecodingCapacity_def]
    refine le_of_not_gt fun hlt ↦ ?_
    have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hev
    let n := max n₀ m
    obtain ⟨C, hpack, _, hrate⟩ := hn₀ n (le_max_left n₀ m)
    have hsup : ((avgRadRateLowerBound L N - ε : ℝ) : EReal) ≤
        ⨆ (C : Set (EuclideanSpace ℝ (Fin n))) (_ : IsAvgRadMultiplePacking n N L C),
          cubePackingRate n C :=
      le_iSup₂_of_le C hpack hrate
    exact (hm n (le_max_right n₀ m)).not_ge hsup
  refine le_of_forall_lt fun w hw ↦ ?_
  cases w with
  | bot => exact bot_lt_iff_ne_bot.mpr (by
      intro heq
      have h1 := hall_eps 1 one_pos
      rw [heq] at h1
      exact (EReal.bot_lt_coe _).not_ge h1)
  | top => exact (not_lt.mpr le_top hw).elim
  | coe wr =>
    have hlt_r : wr < avgRadRateLowerBound L N := EReal.coe_lt_coe_iff.mp hw
    let ε : ℝ := (avgRadRateLowerBound L N - wr) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlt_coe : (wr : EReal) < ((avgRadRateLowerBound L N - ε : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith)
    exact hlt_coe.trans_le (hall_eps ε hε)

/-- **Standard list-decoding capacity lower bound (`\eqref{eqn:compare-lb-ppp}`)**:
for every $N > 0$ and $L \ge 2$,
`((avgRadRateLowerBound L N : ℝ) : EReal) ≤ listDecodingCapacity N L`. -/
theorem listDecodingCapacity_ge_lb_ppp {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L) :
    ((avgRadRateLowerBound L N : ℝ) : EReal) ≤ listDecodingCapacity N L :=
  (avgRadListDecodingCapacity_ge_lb_ppp hN hL).trans
    (avgRadListDecodingCapacity_le_listDecodingCapacity hN.le (by omega))

/-- **Minkowski bound specialization at $L = 2$ (Remark, line 1244)**:
$\frac{1}{2}\ln\frac{1}{8\pi\mathrm{e}N} \le \overline{C}_1(N) \le C_1(N)$ for all $N > 0$. -/
theorem avgRadListDecodingCapacity_ge_minkowski {N : ℝ} (hN : 0 < N) :
    ((2⁻¹ * Real.log (1 / (8 * Real.pi * Real.exp 1 * N)) : ℝ) : EReal) ≤
      avgRadListDecodingCapacity N 2 := by
  rw [← avgRadRateLowerBound_two hN]
  exact avgRadListDecodingCapacity_ge_lb_ppp hN le_rfl

/-- **Blachman–Few unbounded lower bound (`\eqref{eqn:compare-lb-bf-unbdd}`)**:
for every $N > 0$ and $L \ge 2$,
$\frac{1}{2}\ln\frac{L - 1}{4\pi\mathrm{e}NL} \le \overline{C}_{L-1}(N)$. -/
theorem avgRadListDecodingCapacity_ge_blachmanFew {N : ℝ} (hN : 0 < N) {L : ℕ} (hL : 2 ≤ L) :
    ((blachmanFewLowerBound L N : ℝ) : EReal) ≤ avgRadListDecodingCapacity N L :=
  (EReal.coe_le_coe_iff.mpr (blachmanFewLowerBound_le_avgRadRateLowerBound hL hN)).trans
    (avgRadListDecodingCapacity_ge_lb_ppp hN hL)

/-- Zero-noise boundary (line 168, $N \ge 0$): for every $L \ge 2$,
$\overline{C}_{L-1}(0) = \top$. -/
theorem avgRadListDecodingCapacity_zero_eq_top {L : ℕ} (hL : 2 ≤ L) :
    avgRadListDecodingCapacity 0 L = ⊤ := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  refine eq_top_iff.mpr (le_of_forall_lt fun w hw ↦ ?_)
  cases w with
  | bot =>
    have h1 := avgRadListDecodingCapacity_ge_lb_ppp one_pos hL
    have h2 := h1.trans (avgRadListDecodingCapacity_antitone_left zero_le_one L)
    exact (EReal.bot_lt_coe _).trans_le h2
  | top => exact (not_lt.mpr le_top hw).elim
  | coe wr =>
    let N : ℝ := (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * L * (L : ℝ) ^ (((L : ℝ) - 1)⁻¹)) *
      Real.exp (-2 * (wr + 1))
    have hN_pos : 0 < N := by positivity
    have hlb_eq : avgRadRateLowerBound L N = wr + 1 := by
      rw [avgRadRateLowerBound_def]
      have hpow_inv : (L : ℝ) ^ (((L : ℝ) - 1)⁻¹) ≠ 0 :=
        (Real.rpow_pos_of_pos hL_pos _).ne'
      have harg : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) =
          (L : ℝ) ^ (((L : ℝ) - 1)⁻¹) * Real.exp (2 * (wr + 1)) := by
        dsimp only [N]
        field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hL_pos.ne', hL1_pos.ne', hpow_inv]
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
      rw [harg, Real.log_mul hpow_inv (Real.exp_pos _).ne', Real.log_rpow hL_pos, Real.log_exp]
      field_simp [hL1_pos.ne']
      ring
    have hlt : (wr : EReal) < ((avgRadRateLowerBound L N : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by rw [hlb_eq]; linarith)
    exact hlt.trans_le ((avgRadListDecodingCapacity_ge_lb_ppp hN_pos hL).trans
      (avgRadListDecodingCapacity_antitone_left hN_pos.le L))

/-- Zero-noise boundary (line 168, $N \ge 0$): for every $L \ge 2$,
$C_{L-1}(0) = \top$. -/
theorem listDecodingCapacity_zero_eq_top {L : ℕ} (hL : 2 ≤ L) :
    listDecodingCapacity 0 L = ⊤ :=
  top_le_iff.mp ((avgRadListDecodingCapacity_zero_eq_top hL).symm.trans_le
    (avgRadListDecodingCapacity_le_listDecodingCapacity le_rfl (by omega)))

end InfiniteConstellationLB

/-! ### 4. Large-`L` Capacities -/

section LargeListCapacity

/-- Quantitative finite-$L$ gap to `largeListLimit N`: for every $N > 0$ and
$0 < \varepsilon \le 1/2$, there exists $L \ge 2$ with
$L \le 12\,\varepsilon^{-1}\ln\varepsilon^{-1}$ such that
`largeListLimit N - ε ≤ avgRadRateLowerBound L N`. -/
theorem exists_L_avgRadRateLowerBound_ge {N ε : ℝ} (hN : 0 < N) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ 12 * ε⁻¹ * Real.log ε⁻¹ ∧
      largeListLimit N - ε ≤ avgRadRateLowerBound L N := by
  let t : ℝ := ε⁻¹
  have ht_ge2 : 2 ≤ t := by
    dsimp only [t]
    rw [inv_eq_one_div, le_div_iff₀ hε0]
    linarith
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h1
    linarith
  have hlogt_ge : 1 / 2 ≤ Real.log t :=
    hlog2_ge.trans (Real.log_le_log zero_lt_two ht_ge2)
  have hlog4_lt2 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  let L : ℕ := Nat.ceil (t * (Real.log t + 4)) + 2
  have hL_ge2 : 2 ≤ L := by omega
  have hL1_ge : t * (Real.log t + 4) ≤ (L : ℝ) - 1 := by
    have hceil : t * (Real.log t + 4) ≤ (Nat.ceil (t * (Real.log t + 4)) : ℝ) :=
      Nat.le_ceil _
    have hcast : (L : ℝ) - 1 = (Nat.ceil (t * (Real.log t + 4)) : ℝ) + 1 := by
      dsimp only [L]
      push_cast
      ring
    linarith
  have hL_ge10 : (10 : ℝ) ≤ L := by nlinarith
  have hL_le : (L : ℝ) ≤ 12 * ε⁻¹ * Real.log ε⁻¹ := by
    have hceil_lt : (Nat.ceil (t * (Real.log t + 4)) : ℝ) < t * (Real.log t + 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hL_lt : (L : ℝ) < t * (Real.log t + 4) + 3 := by
      dsimp only [L]
      push_cast
      linarith
    have htlog_ge1 : 1 ≤ t * Real.log t := by nlinarith
    have h4t : 4 * t ≤ 8 * (t * Real.log t) := by nlinarith
    have h3 : (3 : ℝ) ≤ 3 * (t * Real.log t) := by linarith
    calc (L : ℝ) ≤ t * Real.log t + 4 * t + 3 := by linarith
      _ ≤ t * Real.log t + 8 * (t * Real.log t) + 3 * (t * Real.log t) := by linarith
      _ = 12 * ε⁻¹ * Real.log ε⁻¹ := by dsimp [t]; ring
  have hL_pos : (0 : ℝ) < L := by linarith
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hlogL_le : Real.log (L : ℝ) ≤ ((L : ℝ) - 1) / (4 * t) + Real.log t + 2 := by
    have hdiv_pos : 0 < (L : ℝ) / (4 * t) := by positivity
    have hsub1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hsplit : Real.log (L : ℝ) = Real.log ((L : ℝ) / (4 * t)) + Real.log (4 * t) := by
      rw [← Real.log_mul hdiv_pos.ne' (by positivity)]
      congr 1
      field_simp [show t ≠ 0 by linarith]
    have h4t_log : Real.log (4 * t) = Real.log 4 + Real.log t :=
      Real.log_mul (by norm_num) (by linarith)
    have hdiv_bound : (L : ℝ) / (4 * t) - 1 ≤ ((L : ℝ) - 1) / (4 * t) := by
      have h1 : (L : ℝ) / (4 * t) - ((L : ℝ) - 1) / (4 * t) = 1 / (4 * t) := by ring
      have h2 : 1 / (4 * t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    linarith
  have hcomb_bound : 1 + Real.log (L : ℝ) ≤ 2 * ε * ((L : ℝ) - 1) := by
    have h1 : 2 * ε * ((L : ℝ) - 1) =
        ((L : ℝ) - 1) / (4 * t) + 7 / 4 * (((L : ℝ) - 1) / t) := by
      dsimp only [t]
      field_simp [hε0.ne']
      ring
    have h2 : Real.log t + 4 ≤ ((L : ℝ) - 1) / t :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hratio_le : 2⁻¹ * Real.log ((L : ℝ) / ((L : ℝ) - 1)) +
      (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) ≤ ε := by
    have hlog_ratio : Real.log ((L : ℝ) / ((L : ℝ) - 1)) ≤ ((L : ℝ) - 1)⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos hL1_pos)
      have hid : (L : ℝ) / ((L : ℝ) - 1) - 1 = ((L : ℝ) - 1)⁻¹ := by
        field_simp [hL1_pos.ne']
        ring
      exact hid ▸ h1
    have hsum_le : 2⁻¹ * Real.log ((L : ℝ) / ((L : ℝ) - 1)) +
        (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) ≤
        (1 + Real.log (L : ℝ)) / (2 * ((L : ℝ) - 1)) := by
      have hid : (1 + Real.log (L : ℝ)) / (2 * ((L : ℝ) - 1)) =
          2⁻¹ * ((L : ℝ) - 1)⁻¹ + (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) := by
        field_simp [hL1_pos.ne']
      rw [hid]
      linarith
    have hdiv_eps : (1 + Real.log (L : ℝ)) / (2 * ((L : ℝ) - 1)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hsum_le.trans hdiv_eps
  refine ⟨L, hL_ge2, hL_le, ?_⟩
  rw [avgRadRateLowerBound_eq_largeListLimit_sub hL_ge2 hN]
  linarith

/-- **Theorem , item (1) (explicit $O(\varepsilon^{-1}\ln
\varepsilon^{-1})$ achievability)**: for every $N > 0$ and $0 < \varepsilon \le 1/2$, there exists
$L \ge 2$ with $L \le 24\,\varepsilon^{-1}\ln(2\varepsilon^{-1})$ such that for all sufficiently
large $n$ there exists an $(N, L - 1)$-average-radius (and hence standard $(N, L - 1)$) multiple
packing $C \subseteq \mathbb{R}^n$ of rate at least $\frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N} -
\varepsilon$, and consequently
$$\left(\frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N} - \varepsilon\right) \le
  \overline{C}_{L-1}(N) \le C_{L-1}(N).$$ -/
theorem exists_multiplePacking_rate_near_largeListCapacity {N ε : ℝ} (hN : 0 < N)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ 24 * ε⁻¹ * Real.log (2 * ε⁻¹) ∧
      ((largeListLimit N - ε : ℝ) : EReal) ≤ avgRadListDecodingCapacity N L ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∃ C : Set (EuclideanSpace ℝ (Fin n)),
          IsAvgRadMultiplePacking n N L C ∧
          IsMultiplePacking n N L C ∧
          ((largeListLimit N - ε : ℝ) : EReal) ≤ cubePackingRate n C) := by
  have hhalf_pos : 0 < ε / 2 := half_pos hε0
  have hhalf_le : ε / 2 ≤ 1 / 2 := by linarith
  obtain ⟨L, hL2, hL_bd, hR_ge⟩ := exists_L_avgRadRateLowerBound_ge hN hhalf_pos hhalf_le
  have hL_bd' : (L : ℝ) ≤ 24 * ε⁻¹ * Real.log (2 * ε⁻¹) := by
    have hinv : (ε / 2)⁻¹ = 2 * ε⁻¹ := by ring
    rw [hinv] at hL_bd
    linarith
  obtain ⟨n₀, hn₀1, hn₀⟩ := exists_periodic_avgRadMultiplePacking_rate_ge hL2 hN hhalf_pos
  have hcap : ((largeListLimit N - ε : ℝ) : EReal) ≤ avgRadListDecodingCapacity N L := by
    have h1 : largeListLimit N - ε ≤ avgRadRateLowerBound L N := by linarith
    exact (EReal.coe_le_coe_iff.mpr h1).trans (avgRadListDecodingCapacity_ge_lb_ppp hN hL2)
  refine ⟨L, hL2, hL_bd', hcap, n₀, hn₀1, fun n hn ↦ ?_⟩
  obtain ⟨C, hpack_avg, hpack_std, hrate⟩ := hn₀ n hn
  have hcoe : ((largeListLimit N - ε : ℝ) : EReal) ≤
      ((avgRadRateLowerBound L N - ε / 2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    linarith
  exact ⟨C, hpack_avg, hpack_std, hcoe.trans hrate⟩

/-- Unrestricted $\varepsilon > 0$ form of Theorem , item (1):
for every $N > 0$ and $\varepsilon > 0$, letting $\varepsilon' = \min(\varepsilon, 1/2)$, there
exists $L \ge 2$ with $L \le 24\,(\varepsilon')^{-1}\ln(2(\varepsilon')^{-1})$ achieving rate at
least $\frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N} - \varepsilon$. -/
theorem exists_multiplePacking_rate_near_largeListCapacity_of_pos {N ε : ℝ} (hN : 0 < N)
    (hε : 0 < ε) :
    ∃ L : ℕ, 2 ≤ L ∧
      (L : ℝ) ≤ 24 * (min ε (1 / 2))⁻¹ * Real.log (2 * (min ε (1 / 2))⁻¹) ∧
      ((largeListLimit N - ε : ℝ) : EReal) ≤ avgRadListDecodingCapacity N L ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∃ C : Set (EuclideanSpace ℝ (Fin n)),
          IsAvgRadMultiplePacking n N L C ∧
          IsMultiplePacking n N L C ∧
          ((largeListLimit N - ε : ℝ) : EReal) ≤ cubePackingRate n C) := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  have hε'_le_ε : ε' ≤ ε := min_le_left ε (1 / 2)
  obtain ⟨L, hL2, hL_bd, hcap, n₀, hn₀1, hn₀⟩ :=
    exists_multiplePacking_rate_near_largeListCapacity hN hε'_pos hε'_le
  have hcoe_le : ((largeListLimit N - ε : ℝ) : EReal) ≤
      ((largeListLimit N - ε' : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith)
  exact ⟨L, hL2, hL_bd, hcoe_le.trans hcap, n₀, hn₀1, fun n hn ↦ by
    obtain ⟨C, h1, h2, h3⟩ := hn₀ n hn
    exact ⟨C, h1, h2, hcoe_le.trans h3⟩⟩

/-- Asymptotic convergence of `avgRadRateLowerBound L N` to `largeListLimit N` as $L \to \infty$
(`N > 0`). -/
theorem tendsto_avgRadRateLowerBound_atTop {N : ℝ} (hN : 0 < N) :
    Tendsto (fun L : ℕ ↦ avgRadRateLowerBound L N) atTop (𝓝 (largeListLimit N)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL_tend : Tendsto (fun L : ℕ ↦ (L : ℝ) / ((L : ℝ) - 1)) atTop (𝓝 1) := by
    have hev : ∀ᶠ L : ℕ in atTop,
        (1 - (L : ℝ)⁻¹)⁻¹ = (L : ℝ) / ((L : ℝ) - 1) :=
      (eventually_ge_atTop 2).mono fun L hL ↦ by
        have hL_ne : (L : ℝ) ≠ 0 := by positivity
        have hL1_ne : (L : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ L := by exact_mod_cast hL
          linarith
        field_simp [hL_ne, hL1_ne]
    refine Tendsto.congr' hev ?_
    have h0 : Tendsto (fun L : ℕ ↦ (1 - (L : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 - (0 : ℝ))⁻¹)) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
        (by norm_num)
    simpa using h0
  have hlog1 : Tendsto (fun L : ℕ ↦ 2⁻¹ * Real.log ((L : ℝ) / ((L : ℝ) - 1))) atTop (𝓝 0) := by
    have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hL_tend).const_mul (2⁻¹ : ℝ)
    simpa [Function.comp_def, Real.log_one] using h1
  have hlog2 : Tendsto (fun L : ℕ ↦ (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ)) atTop (𝓝 0) := by
    have h_ub : ∀ᶠ L : ℕ in atTop,
        0 ≤ (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) ∧
          (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) ≤ Real.sqrt (L : ℝ) / ((L : ℝ) - 1) := by
      refine (eventually_ge_atTop 2).mono fun L hL ↦ ?_
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
        have : (2 : ℝ) ≤ L := by exact_mod_cast hL
        linarith
      have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
      have hlog_sq : Real.log (L : ℝ) = 2 * Real.log (Real.sqrt (L : ℝ)) := by
        rw [← Real.log_rpow hsqrt_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.sq_sqrt hL_pos.le]
      have hlog_sqrt_le : Real.log (Real.sqrt (L : ℝ)) ≤ Real.sqrt (L : ℝ) :=
        (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
      refine ⟨mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.log_nonneg (by linarith)), ?_⟩
      calc (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ)
        _ = ((L : ℝ) - 1)⁻¹ * Real.log (Real.sqrt (L : ℝ)) := by
            rw [hlog_sq]; field_simp [hL1_pos.ne']
        _ ≤ ((L : ℝ) - 1)⁻¹ * Real.sqrt (L : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_sqrt_le (inv_nonneg.mpr hL1_pos.le)
        _ = Real.sqrt (L : ℝ) / ((L : ℝ) - 1) := by ring
    have hsqrt_div : Tendsto (fun L : ℕ ↦ Real.sqrt (L : ℝ) / ((L : ℝ) - 1)) atTop (𝓝 0) := by
      have hev : ∀ᶠ L : ℕ in atTop,
          (1 - (L : ℝ)⁻¹)⁻¹ * (L : ℝ) ^ (-(1 / 2 : ℝ)) =
            Real.sqrt (L : ℝ) / ((L : ℝ) - 1) :=
        (eventually_ge_atTop 2).mono fun L hL ↦ by
          have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
          have hL1_ne : (L : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ L := by exact_mod_cast hL
            linarith
          have hsqrt_ne : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
          have hsub : 1 - (L : ℝ)⁻¹ = ((L : ℝ) - 1) / (L : ℝ) := by
            field_simp [hL_pos.ne']
          rw [Real.rpow_neg hL_pos.le, ← Real.sqrt_eq_rpow, hsub, inv_div]
          field_simp [hL1_ne, hsqrt_ne]
          exact (Real.sq_sqrt hL_pos.le).symm
      refine Tendsto.congr' hev ?_
      have h1 : Tendsto (fun L : ℕ ↦ (1 - (L : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
      have h2 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa using h1.mul h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_div
      (h_ub.mono fun _ h ↦ h.1) (h_ub.mono fun _ h ↦ h.2)
  have hev1 : ∀ᶠ L : ℕ in atTop,
      2⁻¹ * Real.log ((L : ℝ) / ((L : ℝ) - 1)) < ε / 2 :=
    (tendsto_order.mp hlog1).2 (ε / 2) (half_pos hε)
  have hev2 : ∀ᶠ L : ℕ in atTop,
      (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) < ε / 2 :=
    (tendsto_order.mp hlog2).2 (ε / 2) (half_pos hε)
  have hev3 : ∀ᶠ L : ℕ in atTop, 0 ≤ 2⁻¹ * Real.log ((L : ℝ) / ((L : ℝ) - 1)) :=
    (eventually_ge_atTop 2).mono fun L hL ↦ by
      have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
        have : (2 : ℝ) ≤ L := by exact_mod_cast hL
        linarith
      exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hL1_pos).mpr (by linarith)))
  have hev4 : ∀ᶠ L : ℕ in atTop, 0 ≤ (2 * ((L : ℝ) - 1))⁻¹ * Real.log (L : ℝ) :=
    (eventually_ge_atTop 2).mono fun L hL ↦ by
      have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
        have : (2 : ℝ) ≤ L := by exact_mod_cast hL
        linarith
      exact mul_nonneg (inv_nonneg.mpr (by linarith))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L)))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hev1.and (hev2.and (hev3.and hev4))))
  refine ⟨L₀, fun L hL ↦ ?_⟩
  obtain ⟨hL2, ht1, ht2, hb1, hb2⟩ := hL₀ L hL
  rw [Real.dist_eq, avgRadRateLowerBound_eq_largeListLimit_sub hL2 hN, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic convergence of `eliasBassalygoUpperBound L N` to `largeListLimit N` as $L \to \infty$
($N > 0$). -/
theorem tendsto_eliasBassalygoUpperBound_atTop {N : ℝ} (hN : 0 < N) :
    Tendsto (fun L : ℕ ↦ eliasBassalygoUpperBound L N) atTop (𝓝 (largeListLimit N)) := by
  have hev : ∀ᶠ L : ℕ in atTop,
      avgRadRateLowerBound L N ≤ eliasBassalygoUpperBound L N ∧
        eliasBassalygoUpperBound L N ≤ largeListLimit N :=
    (eventually_ge_atTop 2).mono fun L hL ↦
      ⟨(avgRadRateLowerBound_lt_eliasBassalygoUpperBound hL N).le,
       (eliasBassalygoUpperBound_lt_largeListLimit hL hN).le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_avgRadRateLowerBound_atTop hN) tendsto_const_nhds
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- **Large-$L$ convergence of $\overline{C}_{L-1}(N)$**: for every $N > 0$,
$$\lim_{L \to \infty} \overline{C}_{L-1}(N) = \frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N}.$$ -/
theorem tendsto_avgRadListDecodingCapacity_largeList {N : ℝ} (hN : 0 < N) :
    Tendsto (fun L : ℕ ↦ avgRadListDecodingCapacity N L) atTop
      (𝓝 ((largeListLimit N : ℝ) : EReal)) := by
  have hlo : Tendsto (fun L : ℕ ↦ ((avgRadRateLowerBound L N : ℝ) : EReal)) atTop
      (𝓝 ((largeListLimit N : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_avgRadRateLowerBound_atTop hN)
  have hhi : Tendsto (fun L : ℕ ↦ ((eliasBassalygoUpperBound L N : ℝ) : EReal)) atTop
      (𝓝 ((largeListLimit N : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_eliasBassalygoUpperBound_atTop hN)
  have hev : ∀ᶠ L : ℕ in atTop,
      ((avgRadRateLowerBound L N : ℝ) : EReal) ≤ avgRadListDecodingCapacity N L ∧
        avgRadListDecodingCapacity N L ≤ ((eliasBassalygoUpperBound L N : ℝ) : EReal) :=
    (eventually_ge_atTop 2).mono fun L hL ↦
      ⟨avgRadListDecodingCapacity_ge_lb_ppp hN hL,
       avgRadListDecodingCapacity_le_eliasBassalygo hN hL⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- **Large-$L$ convergence of $C_{L-1}(N)$**:
for every $N > 0$,
$$\lim_{L \to \infty} C_{L-1}(N) = \frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N}.$$ -/
theorem tendsto_listDecodingCapacity_largeList_eq {N : ℝ} (hN : 0 < N) :
    Tendsto (fun L : ℕ ↦ listDecodingCapacity N L) atTop
      (𝓝 ((largeListLimit N : ℝ) : EReal)) := by
  have hlo : Tendsto (fun L : ℕ ↦ ((avgRadRateLowerBound L N : ℝ) : EReal)) atTop
      (𝓝 ((largeListLimit N : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_avgRadRateLowerBound_atTop hN)
  have hhi : Tendsto (fun L : ℕ ↦ ((eliasBassalygoUpperBound L N : ℝ) : EReal)) atTop
      (𝓝 ((largeListLimit N : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_eliasBassalygoUpperBound_atTop hN)
  have hev : ∀ᶠ L : ℕ in atTop,
      ((avgRadRateLowerBound L N : ℝ) : EReal) ≤ listDecodingCapacity N L ∧
        listDecodingCapacity N L ≤ ((eliasBassalygoUpperBound L N : ℝ) : EReal) :=
    (eventually_ge_atTop 2).mono fun L hL ↦
      ⟨listDecodingCapacity_ge_lb_ppp hN hL,
       listDecodingCapacity_le_eliasBassalygo hN hL⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- **Theorem **:
for every $N > 0$, $\overline{C}_{\mathrm{LD}}(N) = \frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N}$. -/
theorem avgRadLargeListCapacity_eq {N : ℝ} (hN : 0 < N) :
    avgRadLargeListCapacity N = ((largeListLimit N : ℝ) : EReal) := by
  rw [avgRadLargeListCapacity_def]
  exact (tendsto_avgRadListDecodingCapacity_largeList hN).limsup_eq

/-- **Theorem , `\eqref{eqn:compare-ld-cap-unbdd}`**:
for every $N > 0$, $C_{\mathrm{LD}}(N) = \frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N}$. -/
theorem largeListCapacity_eq {N : ℝ} (hN : 0 < N) :
    largeListCapacity N = ((largeListLimit N : ℝ) : EReal) :=
  tendsto_nhds_unique (tendsto_listDecodingCapacity_largeListCapacity N)
    (tendsto_listDecodingCapacity_largeList_eq hN)

/-- **Large-$L$ coincidence ( item (2), line 1721)**:
for every $N > 0$, $\overline{C}_{\mathrm{LD}}(N) = C_{\mathrm{LD}}(N)$. -/
theorem avgRadLargeListCapacity_eq_largeListCapacity {N : ℝ} (hN : 0 < N) :
    avgRadLargeListCapacity N = largeListCapacity N :=
  (avgRadLargeListCapacity_eq hN).trans (largeListCapacity_eq hN).symm

end LargeListCapacity

/-! ### 5. Radius–Capacity Duality and Unnormalized Radius Erratum -/

section RadiusCapacityDuality

/-- Helper: in `EReal` (or `ℝ≥0∞`), `R < limsup f atTop` implies `∃ᶠ n, R < f n`. -/
private lemma frequently_lt_of_lt_limsup' {α : Type*} [CompleteLinearOrder α]
    (f : ℕ → α) {R : α} (h : R < limsup f atTop) : ∃ᶠ n : ℕ in atTop, R < f n := by
  by_contra hnot
  rw [not_frequently] at hnot
  exact h.not_ge (limsup_le_of_le (by isBoundedDefault) (hnot.mono fun _ hn ↦ le_of_not_gt hn))

/-- Helper: in `EReal` (or `ℝ≥0∞`), `∃ᶠ n, R ≤ f n` implies `R ≤ limsup f atTop`. -/
private lemma le_limsup_of_frequently_le' {α : Type*} [CompleteLinearOrder α]
    (f : ℕ → α) {R : α} (h : ∃ᶠ n : ℕ in atTop, R ≤ f n) : R ≤ limsup f atTop := by
  by_contra hlt
  rw [not_le] at hlt
  have hev : ∀ᶠ n : ℕ in atTop, f n < R := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
  obtain ⟨n, h1, h2⟩ := (h.and_eventually hev).exists
  exact h2.not_ge h1

/-- **Radius–capacity duality (line 888), average-radius lower-to-radius direction**:
for $N \ge 0$, if $R < \overline{C}_{L-1}(N)$, then $N \le \overline{\mathrm{rad}}_L^2(R) / n$
in the normalized sense `ENNReal.ofReal N ≤ optAvgRadSq L R`. -/
theorem le_optAvgRadSq_of_lt_avgRadListDecodingCapacity {N : ℝ} (hN : 0 ≤ N) {L : ℕ}
    {R : EReal} (h : R < avgRadListDecodingCapacity N L) :
    ENNReal.ofReal N ≤ optAvgRadSq L R := by
  rw [avgRadListDecodingCapacity_def] at h
  have hfreq := frequently_lt_of_lt_limsup' _ h
  have hfreq_div : ∃ᶠ n : ℕ in atTop, ENNReal.ofReal N ≤
      ⨆ (C : Set (EuclideanSpace ℝ (Fin n))) (_ : R ≤ cubePackingRate n C),
        codeAvgRadSq n L C / (n : ℝ≥0∞) := by
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
    obtain ⟨C, hC⟩ := lt_iSup_iff.mp hn_lt
    obtain ⟨hpack, hrate⟩ := lt_iSup_iff.mp hC
    refine le_iSup₂_of_le C hrate.le ?_
    have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_netop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn_ne0) (Or.inl hn_netop)]
    have hmul : ENNReal.ofReal N * (n : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) * N) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN, mul_comm]
    rw [isAvgRadMultiplePacking_iff] at hpack
    exact hmul.le.trans hpack.le
  rw [optAvgRadSq_def]
  exact le_limsup_of_frequently_le' _ hfreq_div

/-- **Radius–capacity duality (line 888), average-radius radius-to-capacity direction**:
for $N \ge 0$, if `ENNReal.ofReal N < optAvgRadSq L R`, then
$R \le \overline{C}_{L-1}(N)$. -/
theorem le_avgRadListDecodingCapacity_of_lt_optAvgRadSq {N : ℝ} (hN : 0 ≤ N) {L : ℕ}
    {R : EReal} (h : ENNReal.ofReal N < optAvgRadSq L R) :
    R ≤ avgRadListDecodingCapacity N L := by
  rw [optAvgRadSq_def] at h
  have hfreq := frequently_lt_of_lt_limsup' _ h
  have hfreq_cap : ∃ᶠ n : ℕ in atTop,
      R ≤ ⨆ (C : Set (EuclideanSpace ℝ (Fin n))) (_ : IsAvgRadMultiplePacking n N L C),
        cubePackingRate n C := by
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
    obtain ⟨C, hC⟩ := lt_iSup_iff.mp hn_lt
    obtain ⟨hrate, hrad⟩ := lt_iSup_iff.mp hC
    have hpack : IsAvgRadMultiplePacking n N L C := by
      rw [isAvgRadMultiplePacking_iff]
      have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_netop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hn_ne0) (Or.inl hn_netop)).mp hrad
      rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN, mul_comm] at hmul
    exact le_iSup₂_of_le C hpack hrate
  rw [avgRadListDecodingCapacity_def]
  exact le_limsup_of_frequently_le' _ hfreq_cap

/-- **Radius–capacity duality (line 888), Chebyshev capacity-to-radius direction**:
for $N \ge 0$ and $L \ge 1$, if $R < C_{L-1}(N)$, then
`ENNReal.ofReal N ≤ optChebyshevRadSq L R`. -/
theorem le_optChebyshevRadSq_of_lt_listDecodingCapacity {N : ℝ} (hN : 0 ≤ N) {L : ℕ}
    (hL : 1 ≤ L) {R : EReal} (h : R < listDecodingCapacity N L) :
    ENNReal.ofReal N ≤ optChebyshevRadSq L R := by
  rw [listDecodingCapacity_def] at h
  have hfreq := frequently_lt_of_lt_limsup' _ h
  have hfreq_div : ∃ᶠ n : ℕ in atTop, ENNReal.ofReal N ≤
      ⨆ (C : Set (EuclideanSpace ℝ (Fin n))) (_ : R ≤ cubePackingRate n C),
        codeChebyshevRadSq n L C / (n : ℝ≥0∞) := by
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
    obtain ⟨C, hC⟩ := lt_iSup_iff.mp hn_lt
    obtain ⟨hpack, hrate⟩ := lt_iSup_iff.mp hC
    refine le_iSup₂_of_le C hrate.le ?_
    have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_netop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn_ne0) (Or.inl hn_netop)]
    have hmul : ENNReal.ofReal N * (n : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) * N) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN, mul_comm]
    rw [hmul, codeChebyshevRadSq_def]
    refine le_iInf₂ fun S hS ↦ le_iInf fun hScard ↦ ENNReal.ofReal_le_ofReal ?_
    exact ((isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt hL hN C).mp hpack S hS hScard).le
  rw [optChebyshevRadSq_def]
  exact le_limsup_of_frequently_le' _ hfreq_div

/-- **Radius–capacity duality (line 888), Chebyshev radius-to-capacity direction**:
for $N \ge 0$ and $L \ge 1$, if `ENNReal.ofReal N < optChebyshevRadSq L R`, then
$R \le C_{L-1}(N)$. -/
theorem le_listDecodingCapacity_of_lt_optChebyshevRadSq {N : ℝ} (hN : 0 ≤ N) {L : ℕ}
    (hL : 1 ≤ L) {R : EReal} (h : ENNReal.ofReal N < optChebyshevRadSq L R) :
    R ≤ listDecodingCapacity N L := by
  rw [optChebyshevRadSq_def] at h
  have hfreq := frequently_lt_of_lt_limsup' _ h
  have hfreq_cap : ∃ᶠ n : ℕ in atTop,
      R ≤ ⨆ (C : Set (EuclideanSpace ℝ (Fin n))) (_ : IsMultiplePacking n N L C),
        cubePackingRate n C := by
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
    obtain ⟨C, hC⟩ := lt_iSup_iff.mp hn_lt
    obtain ⟨hrate, hrad⟩ := lt_iSup_iff.mp hC
    have hlt_code : ENNReal.ofReal ((n : ℝ) * N) < codeChebyshevRadSq n L C := by
      have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_netop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hn_ne0) (Or.inl hn_netop)).mp hrad
      rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN, mul_comm] at hmul
    exact le_iSup₂_of_le C (isMultiplePacking_of_lt_codeChebyshevRadSq hL hN hlt_code) hrate
  rw [listDecodingCapacity_def]
  exact le_limsup_of_frequently_le' _ hfreq_cap

/-- Normalized optimal average-radius lower bound implied by Theorem  and
radius–capacity duality: for every $L \ge 2$ and $R \in \mathbb{R}$,
$$\mathrm{optAvgRadSq}(L, R) \ge \frac{L - 1}{2\pi\mathrm{e} L\, L^{1/(L-1)}} \mathrm{e}^{-2R}.$$ -/
theorem optAvgRadSq_ge_ppp {L : ℕ} (hL : 2 ≤ L) (R : ℝ) :
    ENNReal.ofReal ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * L *
        (L : ℝ) ^ (((L : ℝ) - 1)⁻¹)) * Real.exp (-2 * R)) ≤
      optAvgRadSq L (R : EReal) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let c₀ : ℝ := (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * L * (L : ℝ) ^ (((L : ℝ) - 1)⁻¹))
  have hc₀_pos : 0 < c₀ := by positivity
  let X : ℝ := c₀ * Real.exp (-2 * R)
  have hX_pos : 0 < X := by positivity
  refine le_of_forall_lt fun w hw ↦ ?_
  cases w with
  | top => exact (not_lt.mpr le_top hw).elim
  | coe wr =>
    rw [← ENNReal.ofReal_coe_nnreal] at hw ⊢
    have hlt_wr : (wr : ℝ) < X := (ENNReal.ofReal_lt_ofReal_iff hX_pos).mp hw
    let N' : ℝ := ((wr : ℝ) + X) / 2
    have hN'_pos : 0 < N' := by
      have : (0 : ℝ) ≤ wr := wr.2
      dsimp [N']; linarith
    have hN'_lt : N' < X := by dsimp [N']; linarith
    have hwr_lt : (wr : ℝ) < N' := by dsimp [N']; linarith
    have hle_opt : ENNReal.ofReal N' ≤ optAvgRadSq L (R : EReal) := by
      refine le_optAvgRadSq_of_lt_avgRadListDecodingCapacity hN'_pos.le ?_
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_)
        (avgRadListDecodingCapacity_ge_lb_ppp hN'_pos hL)
      have hR_lt : R < 2⁻¹ * Real.log (c₀ / N') := by
        have h1 : Real.exp (2 * R) * N' < c₀ := by
          calc Real.exp (2 * R) * N' < Real.exp (2 * R) * X :=
              mul_lt_mul_of_pos_left hN'_lt (Real.exp_pos _)
            _ = c₀ := by dsimp [X]; rw [← mul_assoc, mul_comm (Real.exp (2 * R)) c₀, mul_assoc,
              ← Real.exp_add]; simp
        have hexp_lt : Real.exp (2 * R) < c₀ / N' := (lt_div_iff₀ hN'_pos).mpr h1
        have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
        rw [Real.log_exp] at hlog
        linarith
      have hlb_eq : avgRadRateLowerBound L N' = 2⁻¹ * Real.log (c₀ / N') := by
        rw [avgRadRateLowerBound_def]
        have hpow_inv : (L : ℝ) ^ (((L : ℝ) - 1)⁻¹) ≠ 0 :=
          (Real.rpow_pos_of_pos hL_pos _).ne'
        have harg : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N' * L) =
            (c₀ / N') * (L : ℝ) ^ (((L : ℝ) - 1)⁻¹) := by
          dsimp only [c₀]
          field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hN'_pos.ne', hL_pos.ne', hpow_inv]
        rw [harg, Real.log_mul (div_pos hc₀_pos hN'_pos).ne' hpow_inv, Real.log_rpow hL_pos]
        field_simp [hL1_pos.ne']
        ring
      exact hlb_eq ▸ hR_lt
    exact ((ENNReal.ofReal_lt_ofReal_iff hN'_pos).mpr hwr_lt).trans_le hle_opt

/-- Normalized optimal Chebyshev radius upper bound implied by Elias–Bassalygo and
radius–capacity duality: for every $L \ge 2$ and $R \in \mathbb{R}$,
$$\mathrm{optChebyshevRadSq}(L, R) \le \frac{L - 1}{2\pi\mathrm{e} L}\,\mathrm{e}^{-2R}.$$ -/
theorem optChebyshevRadSq_le_eliasBassalygo {L : ℕ} (hL : 2 ≤ L) (R : ℝ) :
    optChebyshevRadSq L (R : EReal) ≤
      ENNReal.ofReal ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * L) * Real.exp (-2 * R)) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let N_ub : ℝ := (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * L) * Real.exp (-2 * R)
  have hN_ub_pos : 0 < N_ub := by positivity
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨w, hlt1, hlt2⟩ := exists_between hlt
  have hw_top : w ≠ ⊤ := (hlt2.trans_le le_top).ne
  have hN'_eq : w = ENNReal.ofReal w.toReal := (ENNReal.ofReal_toReal hw_top).symm
  let N' : ℝ := w.toReal
  have hw_ne0 : w ≠ 0 := (zero_le.trans_lt hlt1).ne'
  have hN'_pos : 0 < N' := ENNReal.toReal_pos hw_ne0 hw_top
  have hN_ub_lt : N_ub < N' := by
    rw [hN'_eq] at hlt1
    exact (ENNReal.ofReal_lt_ofReal_iff hN'_pos).mp hlt1
  have hR_le_cap : (R : EReal) ≤ listDecodingCapacity N' L :=
    le_listDecodingCapacity_of_lt_optChebyshevRadSq hN'_pos.le (by omega) (hN'_eq ▸ hlt2)
  have hcap_le_eb := listDecodingCapacity_le_eliasBassalygo hN'_pos hL
  have hR_le_eb : R ≤ 2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N' * L)) :=
    EReal.coe_le_coe_iff.mp (hR_le_cap.trans hcap_le_eb)
  have harg_lt : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N' * L) < Real.exp (2 * R) := by
    have h1 : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N_ub * L) = Real.exp (2 * R) := by
      dsimp only [N_ub]
      field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hL_pos.ne', hL1_pos.ne']
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
    rw [← h1]
    refine div_lt_div_of_pos_left hL1_pos (by positivity) ?_
    have hmul1 : 2 * Real.pi * Real.exp 1 * N_ub < 2 * Real.pi * Real.exp 1 * N' :=
      mul_lt_mul_of_pos_left hN_ub_lt (by positivity)
    exact mul_lt_mul_of_pos_right hmul1 hL_pos
  have hlog_lt : 2⁻¹ * Real.log ((L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N' * L)) < R := by
    have h := Real.log_lt_log (by positivity) harg_lt
    rw [Real.log_exp] at h
    linarith
  linarith

/-! ### 6. Erratum Disproof for Unnormalized Radius Definitions -/

/-- Literal unnormalized average-radius at rate $R$ from
(line 865), without dividing by blocklength $n$. -/
def unnormalizedOptAvgRadSq (L : ℕ) (R : EReal) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
    (_ : R ≤ cubePackingRate n C), codeAvgRadSq n L C) atTop

/-- Definitional unfolding of `unnormalizedOptAvgRadSq`. -/
theorem unnormalizedOptAvgRadSq_def (L : ℕ) (R : EReal) :
    unnormalizedOptAvgRadSq L R =
      limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
        (_ : R ≤ cubePackingRate n C), codeAvgRadSq n L C) atTop := by rfl

/-- Literal unnormalized Chebyshev radius at rate $R$ from
 (line 874), without dividing by blocklength $n$. -/
def unnormalizedOptChebyshevRadSq (L : ℕ) (R : EReal) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
    (_ : R ≤ cubePackingRate n C), codeChebyshevRadSq n L C) atTop

/-- Definitional unfolding of `unnormalizedOptChebyshevRadSq`. -/
theorem unnormalizedOptChebyshevRadSq_def (L : ℕ) (R : EReal) :
    unnormalizedOptChebyshevRadSq L R =
      limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
        (_ : R ≤ cubePackingRate n C), codeChebyshevRadSq n L C) atTop := by rfl

/-- **Erratum Disproof (, lines 865, 874, 888)**:
for every $L \ge 2$ and every real rate $R \in \mathbb{R}$, the literal unnormalized `limsup`
`unnormalizedOptAvgRadSq L (R : EReal)` equals `⊤` (so it cannot stand in finite equivalence with
$\overline{C}_{L-1}(N)$). -/
theorem unnormalizedOptAvgRadSq_eq_top {L : ℕ} (hL : 2 ≤ L) (R : ℝ) :
    unnormalizedOptAvgRadSq L (R : EReal) = ⊤ := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let N : ℝ := (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * L * (L : ℝ) ^ (((L : ℝ) - 1)⁻¹)) *
    Real.exp (-2 * (R + 2))
  have hN_pos : 0 < N := by positivity
  have hlb_eq : avgRadRateLowerBound L N = R + 2 := by
    rw [avgRadRateLowerBound_def]
    have hpow_inv : (L : ℝ) ^ (((L : ℝ) - 1)⁻¹) ≠ 0 :=
      (Real.rpow_pos_of_pos hL_pos _).ne'
    have harg : (L - 1 : ℝ) / (2 * Real.pi * Real.exp 1 * N * L) =
        (L : ℝ) ^ (((L : ℝ) - 1)⁻¹) * Real.exp (2 * (R + 2)) := by
      dsimp only [N]
      field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hL_pos.ne', hL1_pos.ne', hpow_inv]
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
    rw [harg, Real.log_mul hpow_inv (Real.exp_pos _).ne', Real.log_rpow hL_pos, Real.log_exp]
    field_simp [hL1_pos.ne']
    ring
  obtain ⟨n₀, _, hn₀⟩ := exists_periodic_avgRadMultiplePacking_rate_ge hL hN_pos one_pos
  by_contra hne
  let M : ℝ := (unnormalizedOptAvgRadSq L (R : EReal)).toReal + 1
  have hM_pos : 0 < M := by
    linarith [ENNReal.toReal_nonneg (a := unnormalizedOptAvgRadSq L (R : EReal))]
  have hlt_M : unnormalizedOptAvgRadSq L (R : EReal) < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by dsimp [M]; linarith)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (M / N)
  have hev_M : ∀ᶠ m : ℕ in atTop, ENNReal.ofReal M ≤
      ⨆ (C : Set (EuclideanSpace ℝ (Fin m))) (_ : (R : EReal) ≤ cubePackingRate m C),
        codeAvgRadSq m L C := by
    refine (eventually_ge_atTop (max n₀ n₁)).mono fun m hm ↦ ?_
    obtain ⟨C, hpack, _, hrate⟩ := hn₀ m ((le_max_left n₀ n₁).trans hm)
    have hR_le : (R : EReal) ≤ cubePackingRate m C := by
      have hcoe : (R : EReal) ≤ ((avgRadRateLowerBound L N - 1 : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, hlb_eq]
        linarith
      exact hcoe.trans hrate
    have hm_ge : (n₁ : ℝ) ≤ m := by exact_mod_cast (le_max_right n₀ n₁).trans hm
    have hM_le_mN : M ≤ (m : ℝ) * N := by
      have h1 : M / N < (m : ℝ) := hn₁.trans_le hm_ge
      exact ((div_lt_iff₀ hN_pos).mp h1).le
    rw [isAvgRadMultiplePacking_iff] at hpack
    have hmN_le : ENNReal.ofReal M ≤ codeAvgRadSq m L C :=
      (ENNReal.ofReal_le_ofReal hM_le_mN).trans hpack.le
    exact hmN_le.trans (le_iSup₂_of_le C hR_le le_rfl)
  have hle_lim : ENNReal.ofReal M ≤ unnormalizedOptAvgRadSq L (R : EReal) := by
    rw [unnormalizedOptAvgRadSq_def]
    exact le_limsup_of_frequently_le' _ hev_M.frequently
  exact hlt_M.not_ge hle_lim

/-- **Erratum Disproof (, lines 874, 888)**:
for every $L \ge 2$ and every real rate $R \in \mathbb{R}$, the literal unnormalized Chebyshev
`limsup` `unnormalizedOptChebyshevRadSq L (R : EReal)` also equals `⊤`. -/
theorem unnormalizedOptChebyshevRadSq_eq_top {L : ℕ} (hL : 2 ≤ L) (R : ℝ) :
    unnormalizedOptChebyshevRadSq L (R : EReal) = ⊤ := by
  have hle : unnormalizedOptAvgRadSq L (R : EReal) ≤
      unnormalizedOptChebyshevRadSq L (R : EReal) := by
    rw [unnormalizedOptAvgRadSq_def, unnormalizedOptChebyshevRadSq_def]
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    exact iSup₂_le fun C hC ↦ le_iSup₂_of_le C hC (codeAvgRadSq_le_codeChebyshevRadSq n L C)
  rw [unnormalizedOptAvgRadSq_eq_top hL R, top_le_iff] at hle
  exact hle

end RadiusCapacityDuality

end Papers.arxiv_2211_04407

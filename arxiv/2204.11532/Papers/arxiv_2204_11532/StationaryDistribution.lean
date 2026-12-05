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

public import Papers.arxiv_2204_11532.AgeProcess

/-!
# Closed-Form Joint Stationary Distribution of the $Ber/Geo/1/\infty$ Age Process

Closed-form joint stationary distribution $\pi_{(n,m)}$ ($n > m \ge 0$) of the two-dimensional age
process $AoI^{(\infty)}$ for Bernoulli arrival rate $p$ and geometric service rate $\gamma$ in the
subcritical regime $0 < p < \gamma < 1$, column sums $f_m = \sum_{n=m+1}^{\infty} \pi_{(n,m)}$,
strict positivity, total probability mass $1$, canonical `PMF AoIState` and `Measure AoIState`
realizations, verification of all four stationary balance families, and `Kernel.Invariant` for
`aoiInfKernel`.

## Main declarations

- `Papers.arxiv_2204_11532.aoiInfStationary`, `Papers.arxiv_2204_11532.aoiInfColSum`,
  `Papers.arxiv_2204_11532.aoiInfStationary_busy_simplified`,
  `Papers.arxiv_2204_11532.aoiInfStationary_busy_eq_sum`: closed-form joint stationary weights
  $\pi_{(n,m)}$ ($n > m \ge 0$), column sums $f_m$ ($m \ge 0$), cancellation-free busy formula, and
  finite-sum reconstruction identity.
- `Papers.arxiv_2204_11532.aoiInfStationary_pos`,
  `Papers.arxiv_2204_11532.hasSum_aoiInfStationary_col`,
  `Papers.arxiv_2204_11532.hasSum_aoiInfStationary`,
  `Papers.arxiv_2204_11532.tsum_aoiInfStationary`: strict positivity, column-sum evaluation, and
  total probability mass `1`.
- `Papers.arxiv_2204_11532.aoiInfStationaryPMF`,
  `Papers.arxiv_2204_11532.aoiInfStationaryMeasure`,
  `Papers.arxiv_2204_11532.satisfiesAoIStationaryEqns_aoiInfStationary`,
  `Papers.arxiv_2204_11532.invariant_aoiInfKernel`,
  `Papers.arxiv_2204_11532.exists_invariant_and_not_invariant_aoiInfKernel`: canonical stationary
  `PMF` and `Measure`, stationary balance satisfaction, kernel invariance, and non-vacuity witness.

## Source correspondence

Labels below refer to `bare_conf.tex` (`arXiv:2204.11532v1`):

- Theorem 1 (`\label{E7}`–`\label{E8}`): `Papers.arxiv_2204_11532.aoiInfStationary`,
  `Papers.arxiv_2204_11532.aoiInfStationary_empty`,
  `Papers.arxiv_2204_11532.aoiInfStationary_busy`,
  `Papers.arxiv_2204_11532.satisfiesAoIStationaryEqns_aoiInfStationary`,
  `Papers.arxiv_2204_11532.invariant_aoiInfKernel`.
- Proof of Theorem 1 (`\label{E11}`, display at line
  757): `Papers.arxiv_2204_11532.aoiInfColSum`,
  `Papers.arxiv_2204_11532.hasSum_aoiInfStationary_col`,
  `Papers.arxiv_2204_11532.hasSum_aoiInfStationary`,
  `Papers.arxiv_2204_11532.aoiInfStationary_busy_eq_sum`,
  `Papers.arxiv_2204_11532.aoiInfStationary_busy_simplified`.

## Formalization Notes

None in the formulas formalized by this module (see `StationaryUniqueness.lean` and `README.md` for
the intermediate recurrence expansion typo at line 737).
-/

@[expose] public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section StationaryFormula

/-- Closed-form stationary weight `π(n, m)` (`n > m ≥ 0`) of the infinite-size
$Ber/Geo/1/\infty$ two-dimensional age process as a function of arrival rate `p` and service rate
`γ`. -/
noncomputable def aoiInfStationary (p γ : ℝ) (x : AoIState) : ℝ :=
  if x.serviceAge = 0 then
    p / (1 - p) * ((1 - p) ^ x.aoi - (1 - γ) ^ x.aoi)
  else
    p ^ 2 / (1 - p) * (1 - p) ^ x.aoi * ((1 - γ) / (1 - p)) ^ x.serviceAge -
      p * γ * (1 - γ) ^ (x.aoi - 1) +
      p * (γ - p) / ((1 - p) * (1 - γ)) * ((1 - γ) / (1 - p)) ^ x.serviceAge *
        (1 - γ) ^ (x.aoi - x.serviceAge)

/-- Definitional equation for `aoiInfStationary`. -/
lemma aoiInfStationary_def (p γ : ℝ) (x : AoIState) :
    aoiInfStationary p γ x =
      if x.serviceAge = 0 then
        p / (1 - p) * ((1 - p) ^ x.aoi - (1 - γ) ^ x.aoi)
      else
        p ^ 2 / (1 - p) * (1 - p) ^ x.aoi * ((1 - γ) / (1 - p)) ^ x.serviceAge -
          p * γ * (1 - γ) ^ (x.aoi - 1) +
          p * (γ - p) / ((1 - p) * (1 - γ)) * ((1 - γ) / (1 - p)) ^ x.serviceAge *
            (1 - γ) ^ (x.aoi - x.serviceAge) := rfl

/-- Closed-form stationary weight `π(n, 0)` for an empty system with AoI `n ≥ 1`. -/
@[simp, grind =]
lemma aoiInfStationary_empty (p γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    aoiInfStationary p γ ⟨n, 0, hn⟩ = p / (1 - p) * ((1 - p) ^ n - (1 - γ) ^ n) := by
  simp [aoiInfStationary_def]

/-- Closed-form stationary weight `π(n, m)` for a busy server with `n > m ≥ 1`. -/
@[simp, grind =]
lemma aoiInfStationary_busy (p γ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    aoiInfStationary p γ ⟨n, m, hmn⟩ =
      p ^ 2 / (1 - p) * (1 - p) ^ n * ((1 - γ) / (1 - p)) ^ m -
        p * γ * (1 - γ) ^ (n - 1) +
        p * (γ - p) / ((1 - p) * (1 - γ)) * ((1 - γ) / (1 - p)) ^ m * (1 - γ) ^ (n - m) := by
  rw [aoiInfStationary_def]
  simp [show m ≠ 0 by omega]

/-- Closed-form column sum `f_m = ∑_{n=m+1}^∞ π(n, m)` (`m ≥ 0`) of the stationary weights. -/
noncomputable def aoiInfColSum (p γ : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then (γ - p) / ((1 - p) * γ)
  else p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) ^ m

/-- Definitional equation for `aoiInfColSum`. -/
lemma aoiInfColSum_def (p γ : ℝ) (m : ℕ) :
    aoiInfColSum p γ m =
      if m = 0 then (γ - p) / ((1 - p) * γ)
      else p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) ^ m := rfl

/-- Empty-system column sum `f_0 = (γ - p) / ((1 - p) * γ)`. -/
@[simp, grind =]
lemma aoiInfColSum_zero (p γ : ℝ) :
    aoiInfColSum p γ 0 = (γ - p) / ((1 - p) * γ) := by
  simp [aoiInfColSum_def]

/-- Busy-server column sum `f_m` for `m ≥ 1`. -/
@[simp, grind =]
lemma aoiInfColSum_of_pos (p γ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    aoiInfColSum p γ m = p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) ^ m := by
  rw [aoiInfColSum_def]
  simp [show m ≠ 0 by omega]

/-- Cancellation-free representation of `aoiInfStationary` on busy states `n > m ≥ 1` whenever
`p ≠ 1` and `γ ≠ 1`. -/
lemma aoiInfStationary_busy_simplified {p γ : ℝ} (hp1 : p ≠ 1) (hq1 : γ ≠ 1) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) :
    aoiInfStationary p γ ⟨n, m, hmn⟩ =
      p ^ 2 * (1 - p) ^ (n - m - 1) * (1 - γ) ^ m -
        p * γ * (1 - γ) ^ (n - 1) +
        p * (γ - p) / (1 - p) ^ (m + 1) * (1 - γ) ^ (n - 1) := by
  rw [aoiInfStationary_busy p γ hm hmn]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have h1q : 1 - γ ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hn_split : (1 - p) ^ n = (1 - p) ^ (n - m - 1) * (1 - p) * (1 - p) ^ m := by
    conv_lhs => rw [show n = (n - m - 1) + 1 + m by omega]
    rw [pow_add, pow_add, pow_one]
  have hterm1 : p ^ 2 / (1 - p) * (1 - p) ^ n * ((1 - γ) / (1 - p)) ^ m =
      p ^ 2 * (1 - p) ^ (n - m - 1) * (1 - γ) ^ m := by
    rw [div_pow, hn_split]
    field_simp [h1p]
  have hterm3 : p * (γ - p) / ((1 - p) * (1 - γ)) * ((1 - γ) / (1 - p)) ^ m *
      (1 - γ) ^ (n - m) = p * (γ - p) / (1 - p) ^ (m + 1) * (1 - γ) ^ (n - 1) := by
    have hqpow : (1 - γ) ^ m * (1 - γ) ^ (n - m) = (1 - γ) ^ (n - 1) * (1 - γ) := by
      rw [← pow_add, show m + (n - m) = (n - 1) + 1 by omega, pow_succ]
    rw [div_pow, pow_succ (1 - p) m]
    have hden1 : (1 - p) * (1 - γ) ≠ 0 := mul_ne_zero h1p h1q
    have hden2 : (1 - p) ^ m ≠ 0 := pow_ne_zero m h1p
    have hden3 : (1 - p) ^ m * (1 - p) ≠ 0 := mul_ne_zero hden2 h1p
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div (p * (γ - p)),
      div_eq_div_iff (mul_ne_zero hden1 hden2) hden3]
    calc
      p * (γ - p) * (1 - γ) ^ m * (1 - γ) ^ (n - m) * ((1 - p) ^ m * (1 - p))
          = p * (γ - p) * ((1 - γ) ^ m * (1 - γ) ^ (n - m)) *
              ((1 - p) ^ m * (1 - p)) := by ring
      _ = p * (γ - p) * ((1 - γ) ^ (n - 1) * (1 - γ)) *
              ((1 - p) ^ m * (1 - p)) := by rw [hqpow]
      _ = p * (γ - p) * (1 - γ) ^ (n - 1) * ((1 - p) * (1 - γ) * (1 - p) ^ m) := by ring
  rw [hterm1, hterm3]

/-- Finite-sum reconstruction identity expressing `π(n, m)` (`n > m ≥ 1`) in terms of
`π(n - m, 0)` and the column sums `f_{n - 1 - j}` whenever `p ≠ 0, 1` and `γ ≠ 0, 1`. -/
lemma aoiInfStationary_busy_eq_sum {p γ : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hq0 : γ ≠ 0)
    (hq1 : γ ≠ 1) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    aoiInfStationary p γ ⟨n, m, hmn⟩ =
      aoiInfStationary p γ ⟨n - m, 0, by omega⟩ * p * (1 - γ) ^ m +
        p * γ * (1 - p) ^ (n - m - 1) *
          ∑ j ∈ Finset.range m, (1 - γ) ^ j * aoiInfColSum p γ (n - 1 - j) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have h1q : 1 - γ ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hsum_terms :
      (∑ j ∈ Finset.range m, (1 - γ) ^ j * aoiInfColSum p γ (n - 1 - j)) =
        p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) ^ (n - 1) *
          ∑ j ∈ Finset.range m, (1 - p) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [aoiInfColSum_of_pos p γ (by omega), div_pow, div_pow]
    have hpow_q : (1 - γ) ^ j * (1 - γ) ^ (n - 1 - j) = (1 - γ) ^ (n - 1) := by
      rw [← pow_add, show j + (n - 1 - j) = n - 1 by omega]
    have hpow_p : (1 - p) ^ (n - 1) = (1 - p) ^ (n - 1 - j) * (1 - p) ^ j := by
      rw [← pow_add, show (n - 1 - j) + j = n - 1 by omega]
    rw [hpow_p]
    field_simp [h1p, hq0]
    rw [mul_comm _ (γ - p), mul_assoc, hpow_q, mul_comm]
  rw [hsum_terms]
  have hgeom : p * ∑ j ∈ Finset.range m, (1 - p) ^ j = 1 - (1 - p) ^ m := by
    simpa [sub_sub_cancel] using mul_neg_geom_sum (1 - p) m
  have hp_tail : p * γ * (1 - p) ^ (n - m - 1) *
      (p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) ^ (n - 1) *
        ∑ j ∈ Finset.range m, (1 - p) ^ j) =
      p * (γ - p) / (1 - p) ^ (m + 1) * (1 - γ) ^ (n - 1) * (1 - (1 - p) ^ m) := by
    rw [div_pow]
    have hpow_p1 : (1 - p) ^ (n - 1) = (1 - p) ^ (n - m - 1) * (1 - p) ^ m := by
      rw [← pow_add, show (n - m - 1) + m = n - 1 by omega]
    rw [hpow_p1, pow_succ (1 - p) m]
    have h1 : p * γ * (1 - p) ^ (n - m - 1) *
        (p * (γ - p) / ((1 - p) * γ) *
          ((1 - γ) ^ (n - 1) / ((1 - p) ^ (n - m - 1) * (1 - p) ^ m)) *
          ∑ j ∈ Finset.range m, (1 - p) ^ j) =
        p * (γ - p) / ((1 - p) ^ m * (1 - p)) * (1 - γ) ^ (n - 1) *
          (p * ∑ j ∈ Finset.range m, (1 - p) ^ j) := by
      field_simp [hp0, hq0, h1p]
    rw [h1, hgeom]
  rw [hp_tail, aoiInfStationary_empty p γ (n - m) (by omega),
    aoiInfStationary_busy_simplified hp1 hq1 hm hmn]
  have hpow_nm : (1 - p) ^ (n - m) = (1 - p) ^ (n - m - 1) * (1 - p) := by
    rw [← pow_succ, show (n - m - 1) + 1 = n - m by omega]
  have hpow_qm : (1 - γ) ^ (n - m) * (1 - γ) ^ m = (1 - γ) ^ (n - 1) * (1 - γ) := by
    rw [← pow_add, ← pow_succ, show (n - m) + m = (n - 1) + 1 by omega]
  have hleft : p / (1 - p) * ((1 - p) ^ (n - m) - (1 - γ) ^ (n - m)) * p * (1 - γ) ^ m =
      p ^ 2 * (1 - p) ^ (n - m - 1) * (1 - γ) ^ m -
        p ^ 2 / (1 - p) * (1 - γ) ^ (n - 1) * (1 - γ) := by
    have h1 : p / (1 - p) * ((1 - p) ^ (n - m) - (1 - γ) ^ (n - m)) * p * (1 - γ) ^ m =
        p ^ 2 / (1 - p) * ((1 - p) ^ (n - m) * (1 - γ) ^ m) -
          p ^ 2 / (1 - p) * ((1 - γ) ^ (n - m) * (1 - γ) ^ m) := by ring
    rw [h1, hpow_nm, hpow_qm]
    field_simp [h1p]
  have hright : p * (γ - p) / (1 - p) ^ (m + 1) * (1 - γ) ^ (n - 1) * (1 - (1 - p) ^ m) =
      p * (γ - p) / (1 - p) ^ (m + 1) * (1 - γ) ^ (n - 1) -
        p * (γ - p) / (1 - p) * (1 - γ) ^ (n - 1) := by
    rw [pow_succ (1 - p) m]
    field_simp [h1p]
  rw [hleft, hright]
  field_simp [h1p]
  ring

/-- Strict positivity of every stationary probability `π(n, m)` (`n > m ≥ 0`) in the
subcritical regime `0 < p < γ < 1`. -/
theorem aoiInfStationary_pos {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    (x : AoIState) :
    0 < aoiInfStationary p γ x := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - γ := sub_pos.mpr hq1
  have hqp : 1 - γ < 1 - p := by linarith
  rcases x with ⟨n, m, hmn⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [aoiInfStationary_empty p γ n hmn]
    have hpow : (1 - γ) ^ n < (1 - p) ^ n := pow_lt_pow_left₀ hqp h1q.le (by omega)
    exact mul_pos (div_pos hp0 h1p) (sub_pos.mpr hpow)
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [aoiInfStationary_busy_eq_sum hp0.ne' hp1.ne hq0.ne' hq1.ne hm1 hmn]
    have hempty : 0 < aoiInfStationary p γ ⟨n - m, 0, by omega⟩ := by
      rw [aoiInfStationary_empty p γ (n - m) (by omega)]
      have hpow : (1 - γ) ^ (n - m) < (1 - p) ^ (n - m) := pow_lt_pow_left₀ hqp h1q.le (by omega)
      exact mul_pos (div_pos hp0 h1p) (sub_pos.mpr hpow)
    have hterm1 : 0 < aoiInfStationary p γ ⟨n - m, 0, by omega⟩ * p * (1 - γ) ^ m := by positivity
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, (1 - γ) ^ j * aoiInfColSum p γ (n - 1 - j) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [aoiInfColSum_of_pos p γ (by omega)]
      have hgp : 0 < γ - p := sub_pos.mpr hpg
      positivity
    have hterm2 : 0 ≤ p * γ * (1 - p) ^ (n - m - 1) *
        ∑ j ∈ Finset.range m, (1 - γ) ^ j * aoiInfColSum p γ (n - 1 - j) :=
      mul_nonneg (by positivity) hsum_nn
    linarith

/-- Nonnegativity of `aoiInfStationary` when `0 < p < γ < 1`. -/
theorem aoiInfStationary_nonneg {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    (x : AoIState) :
    0 ≤ aoiInfStationary p γ x :=
  (aoiInfStationary_pos hp0 hpg hq1 x).le

end StationaryFormula

section NormalizationAndPMF

/-- Column-wise `HasSum` identity `∑' k, π(k + m + 1, m) = aoiInfColSum p γ m` for
`0 < p < γ < 1`. -/
theorem hasSum_aoiInfStationary_col {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    (m : ℕ) :
    HasSum (fun k : ℕ ↦ aoiInfStationary p γ ⟨k + m + 1, m, by omega⟩) (aoiInfColSum p γ m) := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have h1p1 : 1 - p < 1 := sub_lt_self 1 hp0
  have h1q0 : 0 ≤ 1 - γ := sub_nonneg.mpr hq1.le
  have h1q1 : 1 - γ < 1 := sub_lt_self 1 hq0
  have hgeom_p : HasSum (fun k : ℕ ↦ (1 - p) ^ k) (1 / p) := by
    simpa [one_div, sub_sub_cancel] using hasSum_geometric_of_lt_one h1p0 h1p1
  have hgeom_q : HasSum (fun k : ℕ ↦ (1 - γ) ^ k) (1 / γ) := by
    simpa [one_div, sub_sub_cancel] using hasSum_geometric_of_lt_one h1q0 h1q1
  rcases eq_or_ne m 0 with rfl | hm0
  · have hfn0 : (fun k : ℕ ↦ aoiInfStationary p γ ⟨k + 0 + 1, 0, by omega⟩) =
        fun k : ℕ ↦ p / (1 - p) * ((1 - p) ^ (k + 1) - (1 - γ) ^ (k + 1)) := by
      ext k
      have hst : (⟨k + 0 + 1, 0, by omega⟩ : AoIState) = ⟨k + 1, 0, by omega⟩ :=
        AoIState.ext (show k + 0 + 1 = k + 1 by omega) rfl
      rw [hst, aoiInfStationary_empty]
    rw [hfn0, aoiInfColSum_zero]
    have hp_shift : HasSum (fun k : ℕ ↦ (1 - p) ^ (k + 1)) ((1 - p) / p) := by
      have h := hgeom_p.mul_left (1 - p)
      have hfn : (fun k : ℕ ↦ (1 - p) * (1 - p) ^ k) = fun k : ℕ ↦ (1 - p) ^ (k + 1) := by
        ext k; rw [← pow_succ']
      rw [hfn] at h
      simpa [div_eq_mul_inv] using h
    have hq_shift : HasSum (fun k : ℕ ↦ (1 - γ) ^ (k + 1)) ((1 - γ) / γ) := by
      have h := hgeom_q.mul_left (1 - γ)
      have hfn : (fun k : ℕ ↦ (1 - γ) * (1 - γ) ^ k) = fun k : ℕ ↦ (1 - γ) ^ (k + 1) := by
        ext k; rw [← pow_succ']
      rw [hfn] at h
      simpa [div_eq_mul_inv] using h
    have hdiff := (hp_shift.sub hq_shift).mul_left (p / (1 - p))
    have hval : p / (1 - p) * ((1 - p) / p - (1 - γ) / γ) = (γ - p) / ((1 - p) * γ) := by
      field_simp [hp0.ne', hp1.ne, hq0.ne']
      ring
    rwa [hval] at hdiff
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hfn : (fun k : ℕ ↦ aoiInfStationary p γ ⟨k + m + 1, m, by omega⟩) =
        fun k : ℕ ↦
          p ^ 2 * (1 - γ) ^ m * (1 - p) ^ k - p * γ * (1 - γ) ^ m * (1 - γ) ^ k +
            p * (γ - p) / (1 - p) ^ (m + 1) * (1 - γ) ^ m * (1 - γ) ^ k := by
      ext k
      rw [aoiInfStationary_busy_simplified hp1.ne hq1.ne hm1 (by omega)]
      have hk1 : k + m + 1 - m - 1 = k := by omega
      have hk2 : k + m + 1 - 1 = m + k := by omega
      rw [hk1, hk2, pow_add]
      ring
    rw [hfn, aoiInfColSum_of_pos p γ hm1]
    have h1 := hgeom_p.mul_left (p ^ 2 * (1 - γ) ^ m)
    have h2 := hgeom_q.mul_left (p * γ * (1 - γ) ^ m)
    have h3 := hgeom_q.mul_left (p * (γ - p) / (1 - p) ^ (m + 1) * (1 - γ) ^ m)
    have htot := (h1.sub h2).add h3
    have hval : p ^ 2 * (1 - γ) ^ m * (1 / p) - p * γ * (1 - γ) ^ m * (1 / γ) +
        p * (γ - p) / (1 - p) ^ (m + 1) * (1 - γ) ^ m * (1 / γ) =
        p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) ^ m := by
      rw [div_pow, pow_succ (1 - p) m]
      field_simp [hp0.ne', hp1.ne, hq0.ne']
      ring
    rwa [hval] at htot

/-- Column-wise `tsum` identity `∑' k, π(k + m + 1, m) = aoiInfColSum p γ m` for
`0 < p < γ < 1`. -/
theorem tsum_aoiInfStationary_col {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    (m : ℕ) :
    (∑' k : ℕ, aoiInfStationary p γ ⟨k + m + 1, m, by omega⟩) = aoiInfColSum p γ m :=
  (hasSum_aoiInfStationary_col hp0 hpg hq1 m).tsum_eq

/-- Tail column `HasSum` identity `∑' k, π(k + n, n - 1) = aoiInfColSum p γ (n - 1)` for `n ≥ 1`. -/
theorem hasSum_aoiInfStationary_tail {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ aoiInfStationary p γ ⟨k + n, n - 1, by omega⟩)
      (aoiInfColSum p γ (n - 1)) := by
  have h := hasSum_aoiInfStationary_col hp0 hpg hq1 (n - 1)
  have hfn : (fun k : ℕ ↦ aoiInfStationary p γ ⟨k + (n - 1) + 1, n - 1, by omega⟩) =
      fun k : ℕ ↦ aoiInfStationary p γ ⟨k + n, n - 1, by omega⟩ := by
    ext k
    exact congrArg (aoiInfStationary p γ) (AoIState.ext (show k + (n - 1) + 1 = k + n by omega) rfl)
  rwa [hfn] at h

/-- Total probability mass of `aoiInfStationary` over all states `(n, m)` with `n > m ≥ 0` equals
`1` (`HasSum` form). -/
theorem hasSum_aoiInfStationary {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    HasSum (aoiInfStationary p γ) 1 := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  rw [← aoiStateSigmaEquiv.symm.hasSum_iff]
  have hcol_has : ∀ m : ℕ,
      HasSum (fun k : ℕ ↦ (aoiInfStationary p γ ∘ aoiStateSigmaEquiv.symm) ⟨m, k⟩)
        (aoiInfColSum p γ m) := by
    intro m
    simpa [Function.comp_def] using hasSum_aoiInfStationary_col hp0 hpg hq1 m
  have hr0 : 0 ≤ (1 - γ) / (1 - p) := div_nonneg (sub_nonneg.mpr hq1.le) (sub_nonneg.mpr hp1.le)
  have hr1 : (1 - γ) / (1 - p) < 1 := (div_lt_one (sub_pos.mpr hp1)).mpr (by linarith)
  have hgeom_r : HasSum (fun m : ℕ ↦ ((1 - γ) / (1 - p)) ^ m) (1 / (1 - (1 - γ) / (1 - p))) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hr0 hr1
  have houter : HasSum (aoiInfColSum p γ) 1 := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, aoiInfColSum_zero]
    have hshift : HasSum (fun m : ℕ ↦ aoiInfColSum p γ (m + 1))
        (p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) * (1 / (1 - (1 - γ) / (1 - p)))) := by
      have h := hgeom_r.mul_left (p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)))
      have hfn : (fun m : ℕ ↦
          p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) * ((1 - γ) / (1 - p)) ^ m) =
          fun m : ℕ ↦ aoiInfColSum p γ (m + 1) := by
        ext m
        rw [aoiInfColSum_of_pos p γ (by omega), pow_succ']
        ring
      rwa [hfn] at h
    have hval : 1 - (γ - p) / ((1 - p) * γ) =
        p * (γ - p) / ((1 - p) * γ) * ((1 - γ) / (1 - p)) *
          (1 / (1 - (1 - γ) / (1 - p))) := by
      have h1r : 1 - (1 - γ) / (1 - p) = (γ - p) / (1 - p) := by
        field_simp [hp1.ne]
        ring
      rw [h1r]
      field_simp [hp0.ne', hp1.ne, hq0.ne', (sub_pos.mpr hpg).ne']
      ring
    rwa [← hval] at hshift
  have hcol_tsum : (fun m : ℕ ↦ ∑' k : ℕ, (aoiInfStationary p γ ∘ aoiStateSigmaEquiv.symm) ⟨m, k⟩) =
      aoiInfColSum p γ :=
    funext fun m ↦ (hcol_has m).tsum_eq
  have hsumm : Summable (aoiInfStationary p γ ∘ aoiStateSigmaEquiv.symm) :=
    (summable_sigma_of_nonneg (fun _ ↦ aoiInfStationary_nonneg hp0 hpg hq1 _)).mpr
      ⟨fun m ↦ (hcol_has m).summable, hcol_tsum ▸ houter.summable⟩
  exact houter.sigma_of_hasSum hcol_has hsumm

/-- Total probability mass of `aoiInfStationary` equals `1` (`tsum` form). -/
theorem tsum_aoiInfStationary {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    (∑' x : AoIState, aoiInfStationary p γ x) = 1 :=
  (hasSum_aoiInfStationary hp0 hpg hq1).tsum_eq

/-- Canonical stationary `PMF AoIState` of the infinite-size $Ber/Geo/1/\infty$ age process
for `0 < p < γ < 1`. -/
noncomputable def aoiInfStationaryPMF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    PMF AoIState :=
  ⟨fun x ↦ ENNReal.ofReal (aoiInfStationary p γ x),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (aoiInfStationary_nonneg hp0 hpg hq1)
        (hasSum_aoiInfStationary hp0 hpg hq1).summable,
        tsum_aoiInfStationary hp0 hpg hq1, ENNReal.ofReal_one])⟩

/-- Underlying function of `aoiInfStationaryPMF`. -/
lemma aoiInfStationaryPMF_def {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    (aoiInfStationaryPMF hp0 hpg hq1 : AoIState → ℝ≥0∞) =
      fun x ↦ ENNReal.ofReal (aoiInfStationary p γ x) := rfl

/-- Pointwise evaluation of `aoiInfStationaryPMF`. -/
@[simp, grind =]
lemma aoiInfStationaryPMF_apply {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    (x : AoIState) :
    aoiInfStationaryPMF hp0 hpg hq1 x = ENNReal.ofReal (aoiInfStationary p γ x) := rfl

/-- Canonical stationary probability `Measure AoIState` of the infinite-size $Ber/Geo/1/\infty$
age process for `0 < p < γ < 1`. -/
noncomputable def aoiInfStationaryMeasure {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    Measure AoIState :=
  (aoiInfStationaryPMF hp0 hpg hq1).toMeasure

/-- Definitional equation for `aoiInfStationaryMeasure`. -/
lemma aoiInfStationaryMeasure_def {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    aoiInfStationaryMeasure hp0 hpg hq1 = (aoiInfStationaryPMF hp0 hpg hq1).toMeasure := rfl

/-- `aoiInfStationaryMeasure` is a probability measure on `AoIState`. -/
instance instIsProbabilityMeasureAoIInfStationaryMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    IsProbabilityMeasure (aoiInfStationaryMeasure hp0 hpg hq1) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Singleton extended-real mass of `aoiInfStationaryMeasure`. -/
@[simp, grind =]
theorem aoiInfStationaryMeasure_apply_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) (x : AoIState) :
    aoiInfStationaryMeasure hp0 hpg hq1 {x} = ENNReal.ofReal (aoiInfStationary p γ x) := by
  rw [aoiInfStationaryMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    aoiInfStationaryPMF_apply]

/-- Singleton real mass of `aoiInfStationaryMeasure`. -/
@[simp, grind =]
theorem aoiInfStationaryMeasure_real_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) (x : AoIState) :
    (aoiInfStationaryMeasure hp0 hpg hq1).real {x} = aoiInfStationary p γ x := by
  rw [measureReal_def, aoiInfStationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (aoiInfStationary_nonneg hp0 hpg hq1 x)]

end NormalizationAndPMF

section StationaryBalanceAndInvariance

private lemma tsum_tail_mul_const {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (∑' k : ℕ, aoiInfStationary p γ ⟨k + n, n - 1, by omega⟩ * c) =
      aoiInfColSum p γ (n - 1) * c := by
  rw [tsum_mul_right, (hasSum_aoiInfStationary_tail hp0 hpg hq1 hn).tsum_eq]

/-- For `0 < p < γ < 1`, the closed-form distribution `aoiInfStationary p γ` satisfies all four
families of stationary balance equations `SatisfiesAoIStationaryEqns`. -/
theorem satisfiesAoIStationaryEqns_aoiInfStationary {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    SatisfiesAoIStationaryEqns p γ (aoiInfStationary p γ) := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [satisfiesAoIStationaryEqns_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m hm hmn
    have htail : (∑' k : ℕ, aoiInfStationary p γ ⟨k + n, n - 1, by omega⟩ * p * γ *
        (1 - p) ^ (n - m - 1)) =
        aoiInfColSum p γ (n - 1) * (p * γ * (1 - p) ^ (n - m - 1)) := by
      simpa [mul_assoc] using
        tsum_tail_mul_const hp0 hpg hq1 (by omega) (p * γ * (1 - p) ^ (n - m - 1))
    rw [htail, aoiInfStationary_busy_simplified hp1.ne hq1.ne (by omega) hmn,
      aoiInfStationary_busy_simplified hp1.ne hq1.ne (by omega) (by omega),
      aoiInfColSum_of_pos p γ (by omega), div_pow]
    have hn1 : n - 1 - (m - 1) - 1 = n - m - 1 := by omega
    have hn2 : n - 1 - 1 = n - 2 := by omega
    have hq_pow : (1 - γ) ^ m = (1 - γ) ^ (m - 1) * (1 - γ) := by
      rw [← pow_succ]; congr 1; omega
    have hq_pow2 : (1 - γ) ^ (n - 1) = (1 - γ) ^ (n - 2) * (1 - γ) := by
      rw [← pow_succ]; congr 1; omega
    have hp_pow : (1 - p) ^ (n - 1) = (1 - p) ^ m * (1 - p) ^ (n - m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hn1, hn2, hq_pow, hq_pow2, hp_pow, show m - 1 + 1 = m by omega, pow_succ (1 - p) m]
    field_simp [h1p, hq0.ne']
    ring
  · intro n hn
    have htail : (∑' k : ℕ, aoiInfStationary p γ ⟨k + n, n - 1, by omega⟩ * p * γ *
        (1 - p) ^ (n - 2)) =
        aoiInfColSum p γ (n - 1) * (p * γ * (1 - p) ^ (n - 2)) := by
      simpa [mul_assoc] using
        tsum_tail_mul_const hp0 hpg hq1 (by omega) (p * γ * (1 - p) ^ (n - 2))
    rw [htail, aoiInfStationary_busy_simplified hp1.ne hq1.ne le_rfl (by omega),
      aoiInfStationary_empty p γ (n - 1) (by omega), aoiInfColSum_of_pos p γ (by omega), div_pow]
    have hn1 : n - 1 - 1 = n - 2 := by omega
    have hp_pow : (1 - p) ^ (n - 1) = (1 - p) * (1 - p) ^ (n - 2) := by
      rw [← pow_succ']; congr 1; omega
    have hq_pow : (1 - γ) ^ (n - 1) = (1 - γ) ^ (n - 2) * (1 - γ) := by
      rw [← pow_succ]; congr 1; omega
    rw [hn1, hp_pow, hq_pow]
    field_simp [h1p, hq0.ne']
    ring
  · intro n hn
    have htail : (∑' k : ℕ, aoiInfStationary p γ ⟨k + n, n - 1, by omega⟩ * γ *
        (1 - p) ^ (n - 1)) =
        aoiInfColSum p γ (n - 1) * (γ * (1 - p) ^ (n - 1)) := by
      simpa [mul_assoc] using
        tsum_tail_mul_const hp0 hpg hq1 (by omega) (γ * (1 - p) ^ (n - 1))
    rw [htail, aoiInfStationary_empty p γ n (by omega),
      aoiInfStationary_empty p γ (n - 1) (by omega), aoiInfColSum_of_pos p γ (by omega), div_pow]
    have hp_pow : (1 - p) ^ n = (1 - p) ^ (n - 1) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    have hq_pow : (1 - γ) ^ n = (1 - γ) ^ (n - 1) * (1 - γ) := by
      rw [← pow_succ]; congr 1; omega
    rw [hp_pow, hq_pow]
    field_simp [h1p, hq0.ne']
    ring
  · have htail : (∑' k : ℕ, aoiInfStationary p γ ⟨k + 1, 0, by omega⟩ * p * γ) =
        aoiInfColSum p γ 0 * (p * γ) := by
      simpa [mul_assoc] using tsum_tail_mul_const hp0 hpg hq1 le_rfl (p * γ)
    rw [htail, aoiInfStationary_empty p γ 1 le_rfl, aoiInfColSum_zero]
    field_simp [h1p, hq0.ne']
    ring

/-- For `p, γ ∈ unitInterval` with `0 < p < γ < 1`, `aoiInfStationaryMeasure hp0 hpg hq1` is
invariant under `aoiInfKernel p γ`. -/
theorem invariant_aoiInfKernel {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hpg : (p : ℝ) < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    (aoiInfKernel p γ).Invariant (aoiInfStationaryMeasure hp0 hpg hq1) := by
  rw [invariant_aoiInfKernel_iff]
  have hfn : (fun x : AoIState ↦ (aoiInfStationaryMeasure hp0 hpg hq1).real {x}) =
      aoiInfStationary p γ := by
    ext x
    exact aoiInfStationaryMeasure_real_singleton hp0 hpg hq1 x
  rw [hfn]
  exact satisfiesAoIStationaryEqns_aoiInfStationary hp0 hpg hq1

/-- Non-vacuity witness exhibiting both an invariant stationary probability measure and a
non-invariant probability measure for `aoiInfKernel` on `AoIState`. -/
theorem exists_invariant_and_not_invariant_aoiInfKernel :
    ∃ p γ : unitInterval,
      (∃ μ : Measure AoIState, IsProbabilityMeasure μ ∧ (aoiInfKernel p γ).Invariant μ) ∧
        ∃ ν : Measure AoIState, IsProbabilityMeasure ν ∧ ¬ (aoiInfKernel p γ).Invariant ν := by
  let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let q : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp0 : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 4; norm_num
  have hpg : (p : ℝ) < (q : ℝ) := by change (1 / 4 : ℝ) < 1 / 2; norm_num
  have hq1 : (q : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  let base : AoIState := ⟨1, 0, by omega⟩
  have hnot : ¬ (aoiInfKernel p q).Invariant (Measure.dirac base) := by
    rw [invariant_aoiInfKernel_iff, satisfiesAoIStationaryEqns_def]
    rintro ⟨_, _, _, h4⟩
    have hterm : (fun k : ℕ ↦ (Measure.dirac base : Measure AoIState).real
        {⟨k + 1, 0, by omega⟩} * (p : ℝ) * (q : ℝ)) =
        fun k : ℕ ↦ if k = 0 then (p : ℝ) * (q : ℝ) else 0 := by
      ext k
      split_ifs with hk
      · subst hk
        simp [base]
      · have hne : (⟨k + 1, 0, by omega⟩ : AoIState) ≠ base := by
          intro h
          have ha := congrArg AoIState.aoi h
          dsimp only [base] at ha
          omega
        rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [hne]
    rw [hterm, tsum_ite_eq] at h4
    have hbase1 : (Measure.dirac base : Measure AoIState).real {base} = 1 := by
      simp [base]
    rw [hbase1] at h4
    change (1 : ℝ) = (1 / 4 : ℝ) * (1 / 2 : ℝ) at h4
    norm_num at h4
  refine ⟨p, q, ?_, ⟨Measure.dirac base, inferInstance, hnot⟩⟩
  exact ⟨aoiInfStationaryMeasure hp0 hpg hq1, inferInstance,
    invariant_aoiInfKernel hp0 hpg hq1⟩

end StationaryBalanceAndInvariance

end Papers.arxiv_2204_11532

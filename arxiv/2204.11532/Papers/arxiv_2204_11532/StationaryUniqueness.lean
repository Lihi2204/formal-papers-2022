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

public import Papers.arxiv_2204_11532.StationaryDistribution

/-!
# Constructive Solution and Uniqueness of the Stationary Balance Equations

Direct constructive solution of the four-family stationary balance system
`SatisfiesAoIStationaryEqns` under total probability mass `1`, proving uniqueness of both the
joint stationary weights `aoiInfStationary` and the invariant probability measure
`aoiInfStationaryMeasure`:

1. Column sums `aoiColSum π m = ∑' k, π(k + m + 1, m)` satisfy the tail-series recurrence for
   $m \ge 2$, the constant-coefficient second-order difference equation
   $(1 - p) f_{m} - [(1 - p) + (1 - \gamma)] f_{m-1} + (1 - \gamma) f_{m-2} = 0$ with
   characteristic roots $r_1 = 1$ and $r_2 = (1 - \gamma)/(1 - p) < 1$, and boundary normalization
   determining $f_m$ uniquely.
2. Empty-state probabilities $\pi_{(n,0)}$ satisfy the one-step inhomogeneous recurrence from
   $f_{n-1}$ and $\pi_{(1,0)}$ (together with a counterexample and repaired identity for a sign
   typo in an intermediate display of the source proof), and busy-state probabilities $\pi_{(n,m)}$
   ($n > m \ge 1$) are reconstructed from $\pi_{(n-m,0)}$ and $f_{n-1-j}$.

## Main declarations

- `Papers.arxiv_2204_11532.aoiColSum`, `Papers.arxiv_2204_11532.aoiColSum_rec`,
  `Papers.arxiv_2204_11532.aoiColSum_secondOrder_eq`,
  `Papers.arxiv_2204_11532.aoiColSum_charPoly_factor`,
  `Papers.arxiv_2204_11532.aoiColSum_one_rec`,
  `Papers.arxiv_2204_11532.aoiColSum_eq_aoiInfColSum`: column-sum recurrences, characteristic
  polynomial factorization, and unique geometric determination of $f_m$.
- `Papers.arxiv_2204_11532.busyStationary_eq_sum_of_eqns`,
  `Papers.arxiv_2204_11532.emptyStationary_rec_of_eqns`: diagonal reconstruction of $\pi_{(n,m)}$
  for $n > m \ge 1$ and one-step recurrence for $\pi_{(n,0)}$.
- `Papers.arxiv_2204_11532.eq_aoiInfStationary_of_satisfiesAoIStationaryEqns`,
  `Papers.arxiv_2204_11532.eq_aoiInfStationaryMeasure_of_invariant`: constructive uniqueness of
  the normalized stationary distribution and invariant probability measure.
- `Papers.arxiv_2204_11532.emptyStationary_twoStep_sign_counterexample`,
  `Papers.arxiv_2204_11532.emptyStationary_twoStep_eq`: counterexample and repaired algebraic
  identity for the sign typo at line 737 of `bare_conf.tex` (`arXiv:2204.11532v1`).

## Source correspondence

Labels below refer to `bare_conf.tex` (`arXiv:2204.11532v1`):

- Diagonal busy-state expansion (`\label{E9}`–`\label{E10}`):
  `Papers.arxiv_2204_11532.busyStationary_eq_sum_of_eqns`.
- Column-sum recurrences and characteristic equation (`\label{E11}`–`\label{E15}`, lines 666–671,
  `\label{E18}`–`\label{E20}`): `Papers.arxiv_2204_11532.aoiColSum`,
  `Papers.arxiv_2204_11532.aoiColSum_rec`, `Papers.arxiv_2204_11532.aoiColSum_secondOrder_eq`,
  `Papers.arxiv_2204_11532.aoiColSum_charPoly_factor`,
  `Papers.arxiv_2204_11532.aoiColSum_one_rec`,
  `Papers.arxiv_2204_11532.aoiColSum_eq_aoiInfColSum`.
- Empty-state recurrence (`\label{E23}`–`\label{E25}`) and global uniqueness:
  `Papers.arxiv_2204_11532.emptyStationary_rec_of_eqns`,
  `Papers.arxiv_2204_11532.eq_aoiInfStationary_of_satisfiesAoIStationaryEqns`,
  `Papers.arxiv_2204_11532.eq_aoiInfStationaryMeasure_of_invariant`.

## Formalization Notes

- In `bare_conf.tex` (`arXiv:2204.11532v1`), line 737 (second
  equality of the unnumbered display expanding `\label{E23}` iteratively), the term
  `-(1-\gamma)^{n-1}` inside braces should be `+(1-\gamma)^{n-1}` (as used in `\label{E24}`).
  Formalized in `Papers.arxiv_2204_11532.emptyStationary_twoStep_sign_counterexample` and
  `Papers.arxiv_2204_11532.emptyStationary_twoStep_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section ColumnSumDerivation

/-- Empirical column sum `f_m(π) = ∑' k, π(k + m + 1, m)` of an arbitrary candidate weight
function `π : AoIState → ℝ`. -/
noncomputable def aoiColSum (π : AoIState → ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, (π ∘ aoiStateSigmaEquiv.symm) ⟨m, k⟩

/-- Definitional equation for `aoiColSum`. -/
lemma aoiColSum_def (π : AoIState → ℝ) (m : ℕ) :
    aoiColSum π m = ∑' k : ℕ, (π ∘ aoiStateSigmaEquiv.symm) ⟨m, k⟩ := rfl

private lemma summable_aoiColSum {π : AoIState → ℝ} (hsum : Summable π) :
    Summable (aoiColSum π) :=
  ((aoiStateSigmaEquiv.symm.summable_iff).mpr hsum).sigma

private lemma summable_aoiColSum_factor {π : AoIState → ℝ} (hsum : Summable π) (m : ℕ) :
    Summable (fun k : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨m, k⟩) :=
  ((aoiStateSigmaEquiv.symm.summable_iff).mpr hsum).sigma_factor m

private lemma tsum_aoiColSum_eq {π : AoIState → ℝ} (hsum : Summable π) :
    (∑' m : ℕ, aoiColSum π m) = ∑' x : AoIState, π x := by
  rw [← aoiStateSigmaEquiv.symm.tsum_eq]
  exact ((aoiStateSigmaEquiv.symm.summable_iff).mpr hsum).tsum_sigma.symm

private lemma tsum_tail_eq_aoiColSum {π : AoIState → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩) = aoiColSum π (n - 1) := by
  rw [aoiColSum_def]
  exact tsum_congr fun k ↦ congrArg π (AoIState.ext (show k + n = k + (n - 1) + 1 by omega) rfl)

/-- Diagonal busy-state expansion: for any `π` satisfying `SatisfiesAoIStationaryEqns p γ π` and
any `n > m ≥ 1`, `π(n, m)` equals `π(n - m, 0) * p * (1 - γ)^m` plus the finite weighted sum of
column sums `aoiColSum π (n - 1 - j)` over `0 ≤ j < m`. -/
theorem busyStationary_eq_sum_of_eqns {p γ : ℝ} {π : AoIState → ℝ}
    (heq : SatisfiesAoIStationaryEqns p γ π) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    π ⟨n, m, hmn⟩ =
      π ⟨n - m, 0, by omega⟩ * p * (1 - γ) ^ m +
        p * γ * (1 - p) ^ (n - m - 1) *
          ∑ j ∈ Finset.range m, (1 - γ) ^ j * aoiColSum π (n - 1 - j) := by
  rw [satisfiesAoIStationaryEqns_def] at heq
  rcases heq with ⟨h1, h2, _, _⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d generalizing n with
  | zero =>
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
      Nat.sub_zero]
    have hrow := h2 n (by omega)
    simp_rw [mul_assoc, tsum_mul_right] at hrow
    rw [hrow, tsum_tail_eq_aoiColSum (by omega), show n - 2 = n - 1 - 1 by omega]
    ring
  | succ d ih =>
    have hrow := h1 n (d + 2) (by omega) hmn
    simp_rw [mul_assoc, tsum_mul_right] at hrow
    rw [hrow, tsum_tail_eq_aoiColSum (by omega)]
    have hst : (⟨n - 1, d + 2 - 1, by omega⟩ : AoIState) = ⟨n - 1, d + 1, by omega⟩ :=
      AoIState.ext rfl rfl
    rw [hst, ih (n := n - 1) (by omega) (by omega)]
    have hsub1 : n - 1 - (d + 1) = n - (d + 2) := by omega
    have hsub2 : n - 1 - (d + 1) - 1 = n - (d + 2) - 1 := by omega
    have hst0 : (⟨n - 1 - (d + 1), 0, by omega⟩ : AoIState) = ⟨n - (d + 2), 0, by omega⟩ :=
      AoIState.ext hsub1 rfl
    rw [hst0, hsub2, Finset.sum_range_succ' (fun j ↦ (1 - γ) ^ j * aoiColSum π (n - 1 - j)) (d + 1)]
    have hsum_shift :
        (∑ k ∈ Finset.range (d + 1), (1 - γ) ^ k * aoiColSum π (n - 1 - 1 - k)) * (1 - γ) =
        ∑ k ∈ Finset.range (d + 1), (1 - γ) ^ (k + 1) * aoiColSum π (n - 1 - (k + 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n - 1 - 1 - k = n - 1 - (k + 1) by omega, pow_succ]
      ring
    rw [← hsum_shift, pow_zero, one_mul, Nat.sub_zero, pow_succ (1 - γ) (d + 1)]
    ring

/-- Column-sum tail recurrence: for `m ≥ 2` and summable `π` satisfying
`SatisfiesAoIStationaryEqns p γ π`,
`aoiColSum π m = aoiColSum π (m - 1) * (1 - γ) + p * γ * ∑' j, (1 - p)^j * aoiColSum π (j + m)`. -/
theorem aoiColSum_rec {p γ : ℝ} {π : AoIState → ℝ} (hsum : Summable π)
    (heq : SatisfiesAoIStationaryEqns p γ π) {m : ℕ} (hm : 2 ≤ m) :
    aoiColSum π m = aoiColSum π (m - 1) * (1 - γ) +
      p * γ * ∑' j : ℕ, (1 - p) ^ j * aoiColSum π (j + m) := by
  rw [satisfiesAoIStationaryEqns_def] at heq
  have h1 : ∀ k : ℕ, (π ∘ aoiStateSigmaEquiv.symm) ⟨m, k⟩ =
      (π ∘ aoiStateSigmaEquiv.symm) ⟨m - 1, k⟩ * (1 - γ) +
        p * γ * (1 - p) ^ k * aoiColSum π (k + m) := by
    intro k
    have hrow := heq.1 (k + m + 1) m hm (by omega)
    have hprev : π ⟨k + m + 1 - 1, m - 1, by omega⟩ =
        (π ∘ aoiStateSigmaEquiv.symm) ⟨m - 1, k⟩ :=
      congrArg π (AoIState.ext (show k + m + 1 - 1 = k + (m - 1) + 1 by omega) rfl)
    have hst : ∀ j : ℕ, (⟨j + (k + m + 1), k + m + 1 - 1, by omega⟩ : AoIState) =
        ⟨j + (k + m) + 1, k + m, by omega⟩ := fun j ↦
      AoIState.ext (show j + (k + m + 1) = j + (k + m) + 1 by omega)
        (show k + m + 1 - 1 = k + m by omega)
    have htail : (∑' j : ℕ, π ⟨j + (k + m + 1), k + m + 1 - 1, by omega⟩ * p * γ *
        (1 - p) ^ (k + m + 1 - m - 1)) = p * γ * (1 - p) ^ k * aoiColSum π (k + m) := by
      have hfn : (fun j : ℕ ↦ π ⟨j + (k + m + 1), k + m + 1 - 1, by omega⟩ * p * γ *
          (1 - p) ^ (k + m + 1 - m - 1)) =
          fun j : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨k + m, j⟩ * (p * γ * (1 - p) ^ k) := by
        ext j
        have hexp : k + m + 1 - m - 1 = k := by omega
        rw [hexp, hst j]
        dsimp only [Function.comp_apply, aoiStateSigmaEquiv_symm_mk]
        ring
      rw [hfn, tsum_mul_right, aoiColSum_def]
      ring
    dsimp only [Function.comp_apply, aoiStateSigmaEquiv_symm_mk] at hprev ⊢
    rw [hprev, htail] at hrow
    exact hrow
  have hs_lhs : Summable (fun k : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨m, k⟩) :=
    summable_aoiColSum_factor hsum m
  have hs_prev : Summable (fun k : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨m - 1, k⟩ * (1 - γ)) :=
    (summable_aoiColSum_factor hsum (m - 1)).mul_right (1 - γ)
  have hs_tail : Summable (fun k : ℕ ↦ p * γ * (1 - p) ^ k * aoiColSum π (k + m)) := by
    have hfn : (fun k : ℕ ↦ p * γ * (1 - p) ^ k * aoiColSum π (k + m)) =
        fun k : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨m, k⟩ -
          (π ∘ aoiStateSigmaEquiv.symm) ⟨m - 1, k⟩ * (1 - γ) := by
      ext k; linarith [h1 k]
    rw [hfn]
    exact hs_lhs.sub hs_prev
  have hsum_eq : aoiColSum π m =
      (∑' k : ℕ, (π ∘ aoiStateSigmaEquiv.symm) ⟨m - 1, k⟩ * (1 - γ)) +
      ∑' k : ℕ, p * γ * (1 - p) ^ k * aoiColSum π (k + m) := by
    rw [aoiColSum_def]
    simp_rw [h1]
    exact hs_prev.tsum_add hs_tail
  have hmul : (fun k : ℕ ↦ p * γ * (1 - p) ^ k * aoiColSum π (k + m)) =
      fun k : ℕ ↦ (p * γ) * ((1 - p) ^ k * aoiColSum π (k + m)) := by
    ext k; ring
  rw [hsum_eq, tsum_mul_right, hmul, tsum_mul_left, aoiColSum_def]

private lemma aoiColSum_diff_eq {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {π : AoIState → ℝ}
    (hsum : Summable π) (heq : SatisfiesAoIStationaryEqns p γ π) (k : ℕ) :
    (1 - p) * (aoiColSum π (k + 3) - aoiColSum π (k + 2)) =
      (1 - γ) * (aoiColSum π (k + 2) - aoiColSum π (k + 1)) := by
  have rec_m := aoiColSum_rec hsum heq (m := k + 3) (by omega)
  have rec_m1 := aoiColSum_rec hsum heq (m := k + 2) (by omega)
  have hs_tail : Summable (fun j : ℕ ↦ (1 - p) ^ j * aoiColSum π (j + (k + 2))) := by
    have hsub : Summable (fun j : ℕ ↦ aoiColSum π (j + (k + 2))) :=
      (summable_aoiColSum hsum).comp_injective (add_left_injective (k + 2))
    refine Summable.of_norm_bounded (g := fun j ↦ (1 : ℝ) * ‖aoiColSum π (j + (k + 2))‖)
      (hsub.norm.mul_left 1) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (sub_pos.mpr hp1)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_one₀ (sub_pos.mpr hp1).le (by linarith)) (abs_nonneg _)
  have hshift : (∑' j : ℕ, (1 - p) ^ j * aoiColSum π (j + (k + 2))) =
      aoiColSum π (k + 2) + (1 - p) * ∑' j : ℕ, (1 - p) ^ j * aoiColSum π (j + (k + 3)) := by
    rw [hs_tail.tsum_eq_zero_add]
    simp only [pow_zero, zero_add, one_mul]
    congr 1
    have hmul : (fun j : ℕ ↦ (1 - p) ^ (j + 1) * aoiColSum π (j + 1 + (k + 2))) =
        fun j : ℕ ↦ (1 - p) * ((1 - p) ^ j * aoiColSum π (j + (k + 3))) := by
      ext j
      rw [show j + 1 + (k + 2) = j + (k + 3) by omega, pow_succ']
      ring
    rw [hmul, tsum_mul_left]
  rw [hshift] at rec_m1
  have hk3 : k + 3 - 1 = k + 2 := by omega
  have hk2 : k + 2 - 1 = k + 1 := by omega
  rw [hk3] at rec_m
  rw [hk2] at rec_m1
  linear_combination (1 - p) * rec_m - rec_m1

/-- Second-order constant-coefficient homogeneous difference equation satisfied by the column sums
`aoiColSum π` for all `m ≥ 3` whenever `0 < p < 1`. -/
theorem aoiColSum_secondOrder_eq {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {π : AoIState → ℝ}
    (hsum : Summable π) (heq : SatisfiesAoIStationaryEqns p γ π) {m : ℕ} (hm : 3 ≤ m) :
    (1 - p) * aoiColSum π m - ((1 - p) + (1 - γ)) * aoiColSum π (m - 1) +
      (1 - γ) * aoiColSum π (m - 2) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hdiff := aoiColSum_diff_eq hp0 hp1 hsum heq k
  have hk1 : k + 3 - 1 = k + 2 := by omega
  have hk2 : k + 3 - 2 = k + 1 := by omega
  rw [hk1, hk2]
  linear_combination hdiff

/-- Factorization of the characteristic polynomial of the second-order column-sum difference
equation into `(r - 1) * ((1 - p) * r - (1 - γ))`. -/
theorem aoiColSum_charPoly_factor (p γ r : ℝ) :
    (1 - p) * r ^ 2 - ((1 - p) + (1 - γ)) * r + (1 - γ) =
      (r - 1) * ((1 - p) * r - (1 - γ)) := by
  ring

/-- Boundary column-sum equation at `m = 1` linking `aoiColSum π 1`, `aoiColSum π 0`, and the
weighted tail series over `j ≥ 1`. -/
theorem aoiColSum_one_rec {p γ : ℝ} {π : AoIState → ℝ} (hsum : Summable π)
    (heq : SatisfiesAoIStationaryEqns p γ π) :
    aoiColSum π 1 = aoiColSum π 0 * p * (1 - γ) +
      p * γ * ∑' j : ℕ, (1 - p) ^ j * aoiColSum π (j + 1) := by
  rw [satisfiesAoIStationaryEqns_def] at heq
  have h1 : ∀ k : ℕ, (π ∘ aoiStateSigmaEquiv.symm) ⟨1, k⟩ =
      (π ∘ aoiStateSigmaEquiv.symm) ⟨0, k⟩ * p * (1 - γ) +
        p * γ * (1 - p) ^ k * aoiColSum π (k + 1) := by
    intro k
    have hrow := heq.2.1 (k + 2) (by omega)
    have hprev : π ⟨k + 2 - 1, 0, by omega⟩ = (π ∘ aoiStateSigmaEquiv.symm) ⟨0, k⟩ :=
      congrArg π (AoIState.ext (show k + 2 - 1 = k + 0 + 1 by omega) rfl)
    have hst : ∀ j : ℕ, (⟨j + (k + 2), k + 2 - 1, by omega⟩ : AoIState) =
        ⟨j + (k + 1) + 1, k + 1, by omega⟩ := fun j ↦
      AoIState.ext (show j + (k + 2) = j + (k + 1) + 1 by omega) (show k + 2 - 1 = k + 1 by omega)
    have htail : (∑' j : ℕ, π ⟨j + (k + 2), k + 2 - 1, by omega⟩ * p * γ *
        (1 - p) ^ (k + 2 - 2)) = p * γ * (1 - p) ^ k * aoiColSum π (k + 1) := by
      have hfn : (fun j : ℕ ↦ π ⟨j + (k + 2), k + 2 - 1, by omega⟩ * p * γ *
          (1 - p) ^ (k + 2 - 2)) =
          fun j : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨k + 1, j⟩ * (p * γ * (1 - p) ^ k) := by
        ext j
        have hexp : k + 2 - 2 = k := by omega
        rw [hexp, hst j]
        dsimp only [Function.comp_apply, aoiStateSigmaEquiv_symm_mk]
        ring
      rw [hfn, tsum_mul_right, aoiColSum_def]
      ring
    dsimp only [Function.comp_apply, aoiStateSigmaEquiv_symm_mk] at hprev ⊢
    rw [hprev, htail] at hrow
    exact hrow
  have hs_lhs : Summable (fun k : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨1, k⟩) :=
    summable_aoiColSum_factor hsum 1
  have hs_prev : Summable (fun k : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨0, k⟩ * p * (1 - γ)) := by
    simp_rw [mul_assoc]
    exact (summable_aoiColSum_factor hsum 0).mul_right (p * (1 - γ))
  have hs_tail : Summable (fun k : ℕ ↦ p * γ * (1 - p) ^ k * aoiColSum π (k + 1)) := by
    have hfn : (fun k : ℕ ↦ p * γ * (1 - p) ^ k * aoiColSum π (k + 1)) =
        fun k : ℕ ↦ (π ∘ aoiStateSigmaEquiv.symm) ⟨1, k⟩ -
          (π ∘ aoiStateSigmaEquiv.symm) ⟨0, k⟩ * p * (1 - γ) := by
      ext k; linarith [h1 k]
    rw [hfn]
    exact hs_lhs.sub hs_prev
  have hsum_eq : aoiColSum π 1 =
      (∑' k : ℕ, (π ∘ aoiStateSigmaEquiv.symm) ⟨0, k⟩ * p * (1 - γ)) +
      ∑' k : ℕ, p * γ * (1 - p) ^ k * aoiColSum π (k + 1) := by
    rw [aoiColSum_def]
    simp_rw [h1]
    exact hs_prev.tsum_add hs_tail
  have hmul : (fun k : ℕ ↦ p * γ * (1 - p) ^ k * aoiColSum π (k + 1)) =
      fun k : ℕ ↦ (p * γ) * ((1 - p) ^ k * aoiColSum π (k + 1)) := by
    ext k; ring
  rw [hsum_eq, hmul, tsum_mul_left]
  simp_rw [mul_assoc, tsum_mul_right, aoiColSum_def]

/-- Exact determination of all column sums: for `0 < p < γ < 1`, any `π` with `HasSum π 1`
satisfying `SatisfiesAoIStationaryEqns p γ π` has `aoiColSum π m = aoiInfColSum p γ m` for all
`m : ℕ`. -/
theorem aoiColSum_eq_aoiInfColSum {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    {π : AoIState → ℝ} (hsum : HasSum π 1) (heq : SatisfiesAoIStationaryEqns p γ π) :
    ∀ m : ℕ, aoiColSum π m = aoiInfColSum p γ m := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  set r : ℝ := (1 - γ) / (1 - p)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hq1.le) (sub_nonneg.mpr hp1.le)
  have hr1 : r < 1 := (div_lt_one (sub_pos.mpr hp1)).mpr (by linarith)
  have hstep : ∀ k : ℕ, aoiColSum π (k + 3) - aoiColSum π (k + 2) =
      r * (aoiColSum π (k + 2) - aoiColSum π (k + 1)) := by
    intro k
    have hdiff := aoiColSum_diff_eq hp0 hp1 hsum.summable heq k
    dsimp only [r]
    field_simp [h1p]
    linarith
  have hdiff_pow : ∀ k : ℕ, aoiColSum π (k + 2) - aoiColSum π (k + 1) =
      r ^ k * (aoiColSum π 2 - aoiColSum π 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← ih]
      exact hstep k
  have htend_zero : Tendsto (fun N : ℕ ↦ aoiColSum π (N + 1) - aoiColSum π 1)
      atTop (𝓝 (0 - aoiColSum π 1)) := by
    have ht := (summable_aoiColSum hsum.summable).tendsto_atTop_zero
    exact (ht.comp (tendsto_add_atTop_nat 1)).sub_const (aoiColSum π 1)
  have htend_geom : Tendsto (fun N : ℕ ↦ aoiColSum π (N + 1) - aoiColSum π 1)
      atTop (𝓝 ((aoiColSum π 2 - aoiColSum π 1) * (1 / (1 - r)))) := by
    have hgeom : HasSum (fun k : ℕ ↦ r ^ k) (1 / (1 - r)) := by
      simpa [one_div] using hasSum_geometric_of_lt_one hr0 hr1
    have hsum_eq : (fun N : ℕ ↦ aoiColSum π (N + 1) - aoiColSum π 1) =
        fun N : ℕ ↦ (aoiColSum π 2 - aoiColSum π 1) * ∑ k ∈ Finset.range N, r ^ k := by
      ext N
      rw [Finset.mul_sum]
      have hcongr : (∑ k ∈ Finset.range N, (aoiColSum π 2 - aoiColSum π 1) * r ^ k) =
          ∑ k ∈ Finset.range N, (aoiColSum π (k + 2) - aoiColSum π (k + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm, hdiff_pow k]
      rw [hcongr, Finset.sum_range_sub (fun k ↦ aoiColSum π (k + 1)) N]
    rw [hsum_eq]
    exact hgeom.tendsto_sum_nat.const_mul (aoiColSum π 2 - aoiColSum π 1)
  have hcol2_sub : 0 - aoiColSum π 1 = (aoiColSum π 2 - aoiColSum π 1) * (1 / (1 - r)) :=
    tendsto_nhds_unique htend_zero htend_geom
  have hcol2 : aoiColSum π 2 = r * aoiColSum π 1 := by
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [h1r] at hcol2_sub
    linear_combination -hcol2_sub
  have hcol_succ : ∀ k : ℕ, aoiColSum π (k + 1) = aoiColSum π 1 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hdiff_pow k
      rw [hcol2] at hk
      have h1 : aoiColSum π (k + 2) =
          aoiColSum π (k + 1) + r ^ k * (r * aoiColSum π 1 - aoiColSum π 1) := by linarith
      rw [h1, ih, pow_succ]
      ring
  have hrec1 := aoiColSum_one_rec hsum.summable heq
  have htail1 : (∑' j : ℕ, (1 - p) ^ j * aoiColSum π (j + 1)) = aoiColSum π 1 / γ := by
    have hfn : (fun j : ℕ ↦ (1 - p) ^ j * aoiColSum π (j + 1)) =
        fun j : ℕ ↦ aoiColSum π 1 * (1 - γ) ^ j := by
      ext j
      rw [hcol_succ j]
      dsimp only [r]
      rw [div_pow]
      field_simp [h1p]
    have hgeom_q : HasSum (fun j : ℕ ↦ aoiColSum π 1 * (1 - γ) ^ j) (aoiColSum π 1 / γ) := by
      have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hq1.le) (sub_lt_self 1 hq0)).mul_left
        (aoiColSum π 1)
      simpa [div_eq_mul_inv, sub_sub_cancel] using h
    rw [hfn, hgeom_q.tsum_eq]
  rw [htail1] at hrec1
  have hcol0 : aoiColSum π 0 = aoiColSum π 1 * (1 - p) / (p * (1 - γ)) := by
    have h1q : 1 - γ ≠ 0 := (sub_pos.mpr hq1).ne'
    field_simp [hp0.ne', hq0.ne', h1q] at hrec1 ⊢
    linear_combination -hrec1
  have htot1 : (∑' m : ℕ, aoiColSum π m) = 1 :=
    (tsum_aoiColSum_eq hsum.summable).trans hsum.tsum_eq
  rw [(summable_aoiColSum hsum.summable).tsum_eq_zero_add] at htot1
  have hsum_pos : (∑' k : ℕ, aoiColSum π (k + 1)) = aoiColSum π 1 * (1 - p) / (γ - p) := by
    have hfn : (fun k : ℕ ↦ aoiColSum π (k + 1)) = fun k : ℕ ↦ aoiColSum π 1 * r ^ k :=
      funext hcol_succ
    have hgeom_r : HasSum (fun k : ℕ ↦ aoiColSum π 1 * r ^ k) (aoiColSum π 1 / (1 - r)) := by
      have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (aoiColSum π 1)
      simpa [div_eq_mul_inv] using h
    rw [hfn, hgeom_r.tsum_eq]
    dsimp only [r]
    field_simp [h1p, (sub_pos.mpr hpg).ne']
    ring
  rw [hcol0, hsum_pos] at htot1
  have hcol1 : aoiColSum π 1 = aoiInfColSum p γ 1 := by
    rw [aoiInfColSum_of_pos p γ le_rfl, pow_one]
    have h1q : 1 - γ ≠ 0 := (sub_pos.mpr hq1).ne'
    have hgp : γ - p ≠ 0 := (sub_pos.mpr hpg).ne'
    field_simp [hp0.ne', h1p, hq0.ne', h1q, hgp] at htot1 ⊢
    linear_combination htot1
  intro m
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [hcol0, hcol1, aoiInfColSum_of_pos p γ le_rfl, aoiInfColSum_zero, pow_one]
    have h1q : 1 - γ ≠ 0 := (sub_pos.mpr hq1).ne'
    field_simp [hp0.ne', h1p, hq0.ne', h1q]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hm0)
    rw [hcol_succ k, hcol1, aoiInfColSum_of_pos p γ le_rfl, aoiInfColSum_of_pos p γ (by omega),
      pow_one, pow_succ']
    ring

end ColumnSumDerivation

section UniquenessAndErrata

/-- One-step empty-state recurrence: for `0 < p < γ < 1` and `n ≥ 2`, any `π` with `HasSum π 1`
satisfying `SatisfiesAoIStationaryEqns p γ π` obeys
`π(n, 0) = π(n - 1, 0) * (1 - p) + p * (γ - p) / (1 - p) * (1 - γ)^(n - 1)`. -/
theorem emptyStationary_rec_of_eqns {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    {π : AoIState → ℝ} (hsum : HasSum π 1) (heq : SatisfiesAoIStationaryEqns p γ π)
    {n : ℕ} (hn : 2 ≤ n) :
    π ⟨n, 0, by omega⟩ =
      π ⟨n - 1, 0, by omega⟩ * (1 - p) + p * (γ - p) / (1 - p) * (1 - γ) ^ (n - 1) := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hcol := aoiColSum_eq_aoiInfColSum hp0 hpg hq1 hsum heq (n - 1)
  rw [satisfiesAoIStationaryEqns_def] at heq
  have hrow := heq.2.2.1 n hn
  simp_rw [mul_assoc, tsum_mul_right] at hrow
  rw [hrow, tsum_tail_eq_aoiColSum (by omega), hcol, aoiInfColSum_of_pos p γ (by omega), div_pow]
  congr 1
  field_simp [h1p, hq0.ne']

/-- Counterexample showing that for `0 < p < γ < 1` and `n = k + 3 ≥ 3`, the two-step iterative
recurrence expansion
`(π(k + 1, 0) * (1 - p) + p * (γ - p) / (1 - p) * (1 - γ)^(k + 1)) * (1 - p) +
  p * (γ - p) / (1 - p) * (1 - γ)^(k + 2)`
is not equal to
`π(k + 1, 0) * (1 - p)^2 + p * (γ - p) / (1 - p) * ((1 - p) * (1 - γ)^(k + 1) - (1 - γ)^(k + 2))`
(witnessed at `p = 1 / 4`, `γ = 1 / 2`, `k = 0`). -/
theorem emptyStationary_twoStep_sign_counterexample :
    ∃ (p γ : ℝ) (k : ℕ), 0 < p ∧ p < γ ∧ γ < 1 ∧
      (aoiInfStationary p γ ⟨k + 1, 0, by omega⟩ * (1 - p) +
          p * (γ - p) / (1 - p) * (1 - γ) ^ (k + 1)) * (1 - p) +
        p * (γ - p) / (1 - p) * (1 - γ) ^ (k + 2) ≠
      aoiInfStationary p γ ⟨k + 1, 0, by omega⟩ * (1 - p) ^ 2 +
        p * (γ - p) / (1 - p) * ((1 - p) * (1 - γ) ^ (k + 1) - (1 - γ) ^ (k + 2)) := by
  refine ⟨1 / 4, 1 / 2, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [aoiInfStationary_empty (1 / 4 : ℝ) (1 / 2 : ℝ) 1 le_rfl]
  norm_num

/-- Exact algebraic identity for the two-step iterative recurrence expansion for all `n ≥ 3`:
`(π(n - 2, 0) * (1 - p) + p * (γ - p) / (1 - p) * (1 - γ)^(n - 2)) * (1 - p) +
  p * (γ - p) / (1 - p) * (1 - γ)^(n - 1) =
π(n - 2, 0) * (1 - p)^2 + p * (γ - p) / (1 - p) * ((1 - p) * (1 - γ)^(n - 2) + (1 - γ)^(n - 1))`. -/
theorem emptyStationary_twoStep_eq (p γ : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    (aoiInfStationary p γ ⟨n - 2, 0, by omega⟩ * (1 - p) +
        p * (γ - p) / (1 - p) * (1 - γ) ^ (n - 2)) * (1 - p) +
      p * (γ - p) / (1 - p) * (1 - γ) ^ (n - 1) =
    aoiInfStationary p γ ⟨n - 2, 0, by omega⟩ * (1 - p) ^ 2 +
      p * (γ - p) / (1 - p) * ((1 - p) * (1 - γ) ^ (n - 2) + (1 - γ) ^ (n - 1)) := by
  ring

/-- For `0 < p < γ < 1`, `aoiInfStationary p γ` is the unique summable solution with total mass `1`
to `SatisfiesAoIStationaryEqns`. -/
theorem eq_aoiInfStationary_of_satisfiesAoIStationaryEqns {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) {π : AoIState → ℝ}
    (hsum : HasSum π 1) (heq : SatisfiesAoIStationaryEqns p γ π) :
    ∀ x : AoIState, π x = aoiInfStationary p γ x := by
  let πStar := aoiInfStationary p γ
  have hsumStar : HasSum πStar 1 := hasSum_aoiInfStationary hp0 hpg hq1
  have heqStar : SatisfiesAoIStationaryEqns p γ πStar :=
    satisfiesAoIStationaryEqns_aoiInfStationary hp0 hpg hq1
  have hcol : ∀ m : ℕ, aoiColSum π m = aoiColSum πStar m := fun m ↦
    (aoiColSum_eq_aoiInfColSum hp0 hpg hq1 hsum heq m).trans
      (aoiColSum_eq_aoiInfColSum hp0 hpg hq1 hsumStar heqStar m).symm
  have htail : ∀ (n : ℕ) (hn : 1 ≤ n),
      (∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩) = ∑' k : ℕ, πStar ⟨k + n, n - 1, by omega⟩ := by
    intro n hn
    rw [tsum_tail_eq_aoiColSum hn, tsum_tail_eq_aoiColSum hn, hcol (n - 1)]
  rw [satisfiesAoIStationaryEqns_def] at heq heqStar
  have hempty_succ : ∀ k : ℕ, π ⟨k + 1, 0, by omega⟩ = πStar ⟨k + 1, 0, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      have hL := heq.2.2.2
      have hR := heqStar.2.2.2
      simp_rw [mul_assoc, tsum_mul_right] at hL hR
      have ht1 := htail 1 le_rfl
      simp only [Nat.sub_self] at ht1
      have hst0 : (⟨0 + 1, 0, by omega⟩ : AoIState) = ⟨1, 0, by omega⟩ :=
        AoIState.ext (show 0 + 1 = 1 by omega) rfl
      rw [hst0, hL, hR, ht1]
    | succ k ih =>
      have hL := heq.2.2.1 (k + 2) (by omega)
      have hR := heqStar.2.2.1 (k + 2) (by omega)
      simp_rw [mul_assoc, tsum_mul_right] at hL hR
      have hstL : (⟨k + 2 - 1, 0, by omega⟩ : AoIState) = ⟨k + 1, 0, by omega⟩ :=
        AoIState.ext (show k + 2 - 1 = k + 1 by omega) rfl
      rw [hstL, ih] at hL
      rw [hstL] at hR
      rw [hL, hR, htail (k + 2) (by omega)]
  have hempty : ∀ n : ℕ, (hn : 1 ≤ n) → π ⟨n, 0, hn⟩ = πStar ⟨n, 0, hn⟩ := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact hempty_succ k
  have hmain : ∀ m n : ℕ, (hmn : m < n) → π ⟨n, m, hmn⟩ = πStar ⟨n, m, hmn⟩ := by
    intro m
    induction m with
    | zero =>
      intro n hmn
      exact hempty n hmn
    | succ m ih =>
      intro n hmn
      rcases eq_or_ne m 0 with rfl | hm0
      · have hn2 : 2 ≤ n := by omega
        have hL := heq.2.1 n hn2
        have hR := heqStar.2.1 n hn2
        simp_rw [mul_assoc, tsum_mul_right] at hL hR
        rw [hL, hR, hempty (n - 1) (by omega), htail n (by omega)]
      · have hm2 : 2 ≤ m + 1 := by omega
        have hL := heq.1 n (m + 1) hm2 hmn
        have hR := heqStar.1 n (m + 1) hm2 hmn
        simp_rw [mul_assoc, tsum_mul_right] at hL hR
        have hprev := ih (n - 1) (by omega)
        have hst : (⟨n - 1, (m + 1) - 1, by omega⟩ : AoIState) = ⟨n - 1, m, by omega⟩ :=
          AoIState.ext rfl (show (m + 1) - 1 = m by omega)
        rw [hst, hprev] at hL
        rw [hst] at hR
        rw [hL, hR, htail n (by omega)]
  rintro ⟨n, m, hmn⟩
  exact hmain m n hmn

/-- For `p, γ ∈ unitInterval` with `0 < p < γ < 1`, `aoiInfStationaryMeasure hp0 hpg hq1` is the
unique probability measure invariant under `aoiInfKernel p γ`. -/
theorem eq_aoiInfStationaryMeasure_of_invariant {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hpg : (p : ℝ) < (γ : ℝ)) (hq1 : (γ : ℝ) < 1)
    (μ : Measure AoIState) [IsProbabilityMeasure μ] (hinv : (aoiInfKernel p γ).Invariant μ) :
    μ = aoiInfStationaryMeasure hp0 hpg hq1 := by
  have heq_stat : SatisfiesAoIStationaryEqns p γ (fun x : AoIState ↦ μ.real {x}) :=
    (invariant_aoiInfKernel_iff p γ μ).mp hinv
  have huniv : (∑' x : AoIState, μ {x}) = 1 := by
    have h := Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
    simpa [measure_univ] using h
  have htsum : (∑' x : AoIState, μ.real {x}) = 1 := by
    simp_rw [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq (fun x ↦ measure_ne_top μ {x}), huniv, ENNReal.toReal_one]
  have hsum_real : HasSum (fun x : AoIState ↦ μ.real {x}) 1 := by
    have h := ENNReal.hasSum_toReal (f := fun x : AoIState ↦ μ {x})
      (by rw [huniv]; exact ENNReal.one_ne_top)
    have h' : HasSum (fun x : AoIState ↦ μ.real {x}) (∑' x : AoIState, μ.real {x}) := h
    rwa [htsum] at h'
  have hpoint := eq_aoiInfStationary_of_satisfiesAoIStationaryEqns hp0 hpg hq1 hsum_real heq_stat
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [aoiInfStationaryMeasure_apply_singleton, ← hpoint x, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ {x})]

end UniquenessAndErrata

end Papers.arxiv_2204_11532

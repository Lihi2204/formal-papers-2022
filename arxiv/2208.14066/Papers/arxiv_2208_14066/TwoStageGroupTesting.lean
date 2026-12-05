module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2208_14066.ExplicitBounds
public import Papers.arxiv_2208_14066.SelectorExplicitBounds

/-!
# Explicit Selector Length Bounds, Minimum LLL Lengths, and Two-Stage Group Testing

This module formalizes:
- Minimum-integer `t` formulations of Theorem 2.7 and Theorem 3.3.
- Corollary 3.4 and the global maximum of `x ^ (1 / x)` at `x = e`
  (`main.tex` line 375).
- Verbatim Lemma 3.6 (`\label{lem:selectorList}`, `main.tex` lines 381–385) for `P.card ≤ q` and
  two-stage group testing with runlength constraints (`main.tex` lines 387–394, Equation (21)
  `\label{eq:optsel}`) across the entire regime `1 ≤ k`, `2 * k ≤ n`.
- Concrete intended-domain non-vacuity witnesses (`t < n`) jointly exercising the hypotheses and
  code existence guarantees of Sections II and III.

## Main declarations

- `Papers.arxiv_2208_14066.exists_min_length_isWeightedRunlengthSuperimposedCode_of_lll_bound`
  and `Papers.arxiv_2208_14066.exists_min_length_isWeightedRunlengthSelector_of_lll_bound`:
  minimum-integer `t` formulations of Theorems 2.7 and 3.3.
- `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_ceil_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_self_ceil_bound`, and
  `Papers.arxiv_2208_14066.counterexample_cor_selBoundOnT_k_one`: ceiling length bounds for
  `(k, n, d, p, w)`-selectors (Corollary 3.4, repaired general case, verbatim `p = k`
  specialization, and `k = 1` boundary counterexample).
- `Papers.arxiv_2208_14066.rpow_inv_self_le_exp_inv_exp`: global maximum of `x ^ (1 / x)` at
  `x = e` (`main.tex` line 375).
- `Papers.arxiv_2208_14066.syndromeVec`, `Papers.arxiv_2208_14066.coveredCols`,
  `Papers.arxiv_2208_14066.subset_coveredCols_syndromeVec`,
  `Papers.arxiv_2208_14066.card_coveredCols_sdiff_le_of_isRunlengthSelector`,
  `Papers.arxiv_2208_14066.card_coveredCols_sdiff_le_sub`,
  `Papers.arxiv_2208_14066.card_coveredCols_sdiff_le_sub_of_card_eq`,
  `Papers.arxiv_2208_14066.card_coveredCols_le_of_isRunlengthSelector`,
  `Papers.arxiv_2208_14066.twoStage_candidate_pool_bounds`,
  `Papers.arxiv_2208_14066.exists_twoStage_selector_bound`, and
  `Papers.arxiv_2208_14066.exists_twoStage_selector_bound_bigo`: Stage-1 syndrome vector, covered
  candidate pool, Lemma 3.6 false-positive bound `≤ k - q - 1`, and two-stage group testing
  correctness and verbatim `2 * d * ln(n / k) + O(k * ln(n / k))` total-test upper bounds
  (Equation (21)).
- `Papers.arxiv_2208_14066.nonvacuity_superimposed_lll_and_bounds` and
  `Papers.arxiv_2208_14066.nonvacuity_selectors_and_twoStage`: concrete intended-domain
  non-vacuity witnesses (`t < n`) for Sections II and III.

## Source correspondence

- Section II, Theorem 2.7 (`\label{th:LLExistence}`, lines 164–169) and Section III, Theorem 3.3
  (`\label{th:LLSelectors}`, lines 325–330):
  `Papers.arxiv_2208_14066.exists_min_length_isWeightedRunlengthSuperimposedCode_of_lll_bound`,
  `Papers.arxiv_2208_14066.exists_min_length_isWeightedRunlengthSelector_of_lll_bound`.
- Section III, Corollary 3.4 (`\label{cor:selBoundOnT}`, lines 350–358):
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_ceil_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_self_ceil_bound`,
  `Papers.arxiv_2208_14066.counterexample_cor_selBoundOnT_k_one`.
- Section III, Corollary 3.5 (`\label{cor:selBoundExplicit}`, line 375):
  `Papers.arxiv_2208_14066.rpow_inv_self_le_exp_inv_exp` (with the verbatim Corollary 3.5 bounds
  provided in `Papers.arxiv_2208_14066.SelectorExplicitBounds`).
- Section III-A, Lemma 3.6 (`\label{lem:selectorList}`, lines 381–385) and two-stage procedure
  (lines 387–394):
  `Papers.arxiv_2208_14066.syndromeVec`, `Papers.arxiv_2208_14066.coveredCols`,
  `Papers.arxiv_2208_14066.subset_coveredCols_syndromeVec`,
  `Papers.arxiv_2208_14066.card_coveredCols_sdiff_le_of_isRunlengthSelector`,
  `Papers.arxiv_2208_14066.card_coveredCols_sdiff_le_sub`,
  `Papers.arxiv_2208_14066.card_coveredCols_sdiff_le_sub_of_card_eq`,
  `Papers.arxiv_2208_14066.card_coveredCols_le_of_isRunlengthSelector`,
  `Papers.arxiv_2208_14066.twoStage_candidate_pool_bounds`,
  `Papers.arxiv_2208_14066.exists_twoStage_selector_bound`,
  `Papers.arxiv_2208_14066.exists_twoStage_selector_bound_bigo`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14066

/-! ### Minimum-integer `t` formulations of Theorems 2.7 and 3.3 -/

private lemma lll_ineq_of_gt_ceil {A B F : ℝ} {w t : ℕ}
    (hB_pos : 0 < B) (hF_pos : 0 < F) (hw : 1 ≤ w)
    (ht_ge : A + B * F ^ (1 / (w : ℝ)) ≤ (t : ℝ)) :
    A < (t : ℝ) ∧ F * (B / ((t : ℝ) - A)) ^ w ≤ 1 := by
  have hFrpow_pos : 0 < F ^ (1 / (w : ℝ)) := Real.rpow_pos_of_pos hF_pos _
  have ht_gt : A < (t : ℝ) := by
    have : 0 < B * F ^ (1 / (w : ℝ)) := mul_pos hB_pos hFrpow_pos
    linarith
  have hden_pos : 0 < (t : ℝ) - A := sub_pos.mpr ht_gt
  have hw_ne_zero : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hFrpow_pow : (F ^ (1 / (w : ℝ))) ^ w = F := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hF_pos),
      one_div_mul_cancel hw_ne_zero, Real.rpow_one]
  have hpow_le : F * B ^ w ≤ ((t : ℝ) - A) ^ w := by
    calc F * B ^ w = B ^ w * (F ^ (1 / (w : ℝ))) ^ w := by rw [hFrpow_pow, mul_comm]
      _ = (B * F ^ (1 / (w : ℝ))) ^ w := (mul_pow B _ w).symm
      _ ≤ ((t : ℝ) - A) ^ w :=
        pow_le_pow_left₀ (le_of_lt (mul_pos hB_pos hFrpow_pos)) (by linarith) w
  refine ⟨ht_gt, ?_⟩
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos hden_pos w)]
  exact hpow_le

private lemma exists_min_nat_lll_bound {A B F : ℝ} {w : ℕ}
    (hB_pos : 0 < B) (hF_pos : 0 < F) (hw : 1 ≤ w) :
    ∃ t : ℕ,
      (A < (t : ℝ) ∧ F * (B / ((t : ℝ) - A)) ^ w ≤ 1) ∧
      (∀ t' : ℕ, (A < (t' : ℝ) ∧ F * (B / ((t' : ℝ) - A)) ^ w ≤ 1) → t ≤ t') := by
  classical
  let P : ℕ → Prop := fun t ↦ A < (t : ℝ) ∧ F * (B / ((t : ℝ) - A)) ^ w ≤ 1
  have hex : ∃ t : ℕ, P t := by
    let t₀ : ℕ := Nat.ceil (A + B * F ^ (1 / (w : ℝ))) + 1
    have ht₀_ge : A + B * F ^ (1 / (w : ℝ)) ≤ (t₀ : ℝ) := by
      have hceil : A + B * F ^ (1 / (w : ℝ)) ≤
          (Nat.ceil (A + B * F ^ (1 / (w : ℝ))) : ℝ) := Nat.le_ceil _
      push_cast [t₀]
      linarith
    exact ⟨t₀, lll_ineq_of_gt_ceil hB_pos hF_pos hw ht₀_ge⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun t' ht' ↦ Nat.find_min' hex ht'⟩

private lemma lll_b_pos {k w : ℕ} (hk : 2 ≤ k) (hw : 1 ≤ w) :
    0 < (w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2 := by
  have hw_r : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- **Minimum-integer formulation of Theorem 2.7 (`\label{th:LLExistence}`, `main.tex` lines
164–169)**: for `2 ≤ k ≤ n` and `1 ≤ w`, there exists a minimum integer `t` with
`(w - 1) * d + (w - 1) / 2 < t` satisfying the disjoint-support LLL inequality of Theorem 2.7,
and for that minimum `t` there exists a `(k, n, d, w)`-superimposed code of length `t`. -/
theorem exists_min_length_isWeightedRunlengthSuperimposedCode_of_lll_bound {k n d w : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hw : 1 ≤ w) :
    ∃ t : ℕ,
      (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ) ∧
        Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
          (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
            ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1) ∧
      (∀ t' : ℕ,
        (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t' : ℝ) ∧
          Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
            (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
              ((t' : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1) →
        t ≤ t') ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  let A : ℝ := ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2
  let B : ℝ := (w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2
  let F : ℝ := Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))
  have hF_pos : 0 < F := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff_pos : (0 : ℝ) < (n.choose k : ℝ) - ((n - k).choose k : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (choose_sub_lt_choose (by omega) hkn))
    dsimp [F]; positivity
  obtain ⟨t, ht_spec, ht_min⟩ := exists_min_nat_lll_bound (lll_b_pos hk hw) hF_pos hw
  dsimp only [A, B, F] at ht_spec
  rw [← sub_sub] at ht_spec
  refine ⟨t, ht_spec, fun t' ht' ↦ ht_min t' (by dsimp only [A, B, F]; rwa [← sub_sub]),
    exists_isWeightedRunlengthSuperimposedCode_of_lll_bound hk hkn hw ht_spec.1 ht_spec.2⟩

/-- **Minimum-integer formulation of Theorem 3.3 (`\label{th:LLSelectors}`, `main.tex` lines
325–330)**: for `1 ≤ p ≤ k ≤ n` with `2 ≤ k` and `1 ≤ w`, there exists a minimum integer `t` with
`(w - 1) * d + (w - 1) / 2 < t` satisfying the LLL inequality of Theorem 3.3, and for that
minimum `t` there exists a `(k, n, d, p, w)`-selector of length `t`. -/
theorem exists_min_length_isWeightedRunlengthSelector_of_lll_bound {k d p w n : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) (hkn : k ≤ n) (hk : 2 ≤ k) (hw : 1 ≤ w) :
    ∃ t : ℕ,
      (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ) ∧
        Real.exp 1 * (k.choose (p - 1) : ℝ) *
          ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
          (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
            ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1) ∧
      (∀ t' : ℕ,
        (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t' : ℝ) ∧
          Real.exp 1 * (k.choose (p - 1) : ℝ) *
            ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
            (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
              ((t' : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1) →
        t ≤ t') ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSelector k d p w M := by
  let A : ℝ := ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2
  let B : ℝ := (w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2
  let F : ℝ :=
    Real.exp 1 * (k.choose (p - 1) : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))
  have hF_pos : 0 < F := by
    have h_choose_p_pos : (0 : ℝ) < (k.choose (p - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hdiff_pos : (0 : ℝ) < (n.choose k : ℝ) - ((n - k).choose k : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (choose_sub_choose_pos (by omega) hkn))
    dsimp [F]; positivity
  obtain ⟨t, ht_spec, ht_min⟩ := exists_min_nat_lll_bound (lll_b_pos hk hw) hF_pos hw
  dsimp only [A, B, F] at ht_spec
  rw [← sub_sub] at ht_spec
  refine ⟨t, ht_spec, fun t' ht' ↦ ht_min t' (by dsimp only [A, B, F]; rwa [← sub_sub]),
    exists_isWeightedRunlengthSelector_of_lll_bound hp hpk hkn hk hw ht_spec.1 ht_spec.2⟩

/-! ### Ceiling length bound for `(k, n, d, p, w)`-selectors (Corollary 3.4) -/

/-- Repaired Corollary 3.4 (`\label{cor:selBoundOnT}`, `main.tex` lines 350–358): for
`1 ≤ p ≤ k ≤ n` with `2 ≤ k` and `1 ≤ w`, there exists a `(k, n, d, p, w)`-selector of length
$$t = \left\lceil (w - 1) d + \frac{w - 1}{2} + \left(w (k - 1) - \frac{w - 1}{2}\right)
  \left(e \binom{k}{p - 1} \left[\binom{n}{k} - \binom{n - k}{k}\right]\right)^{1 / w}
  \right\rceil.$$ -/
theorem exists_isWeightedRunlengthSelector_ceil_bound {k d p w n : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) (hkn : k ≤ n) (hk : 2 ≤ k) (hw : 1 ≤ w) :
    let t : ℕ :=
      Nat.ceil
        (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
          ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
            (Real.exp 1 * (k.choose (p - 1) : ℝ) *
              ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) ^ (1 / (w : ℝ)))
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSelector k d p w M := by
  intro t
  let A : ℝ := ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2
  let B : ℝ := (w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2
  let F : ℝ :=
    Real.exp 1 * (k.choose (p - 1) : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))
  have hF_pos : 0 < F := by
    have : (0 : ℝ) < (k.choose (p - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have : (0 : ℝ) < (n.choose k : ℝ) - ((n - k).choose k : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (choose_sub_choose_pos (by omega) hkn))
    dsimp [F]; positivity
  obtain ⟨ht_gt, hlll⟩ :=
    lll_ineq_of_gt_ceil (A := A) (t := t) (lll_b_pos hk hw) hF_pos hw (Nat.le_ceil _)
  dsimp only [A, B, F] at hlll
  rw [← sub_sub] at hlll
  exact exists_isWeightedRunlengthSelector_of_lll_bound hp hpk hkn hk hw ht_gt hlll

/-- In the superimposed-code regime `p = k`, the paper's exponent `1 / (w * (k - p + 1))` equals
`1 / w`, so Equation (20) of Corollary 3.4 (`\label{cor:selBoundOnT}`, `main.tex` line 353)
holds verbatim. -/
theorem exists_isWeightedRunlengthSelector_self_ceil_bound {k d p w n : ℕ}
    (hpk_eq : p = k) (hkn : k ≤ n) (hk : 2 ≤ k) (hw : 1 ≤ w) :
    let t : ℕ :=
      Nat.ceil
        (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
          ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
            (Real.exp 1 * (k.choose (p - 1) : ℝ) *
              ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) ^
              (1 / ((w : ℝ) * ((k - p + 1 : ℕ) : ℝ))))
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSelector k d p w M := by
  subst hpk_eq
  intro t
  have ht_eq :
      t =
        Nat.ceil
          (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
            ((w : ℝ) * ((p : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
              (Real.exp 1 * (p.choose (p - 1) : ℝ) *
                ((n.choose p : ℝ) - ((n - p).choose p : ℝ))) ^ (1 / (w : ℝ))) := by
    dsimp [t]
    simp only [Nat.sub_self, Nat.zero_add, Nat.cast_one, mul_one]
  rw [ht_eq]
  exact exists_isWeightedRunlengthSelector_ceil_bound (d := d) (by omega) le_rfl hkn hk hw

/-- Concrete counterexample showing that the `2 ≤ k` hypothesis in Corollary 3.4
(`\label{cor:selBoundOnT}`, `main.tex` lines 350–358, Equation (20)) is necessary: at
`(k, n, d, p, w) = (1, 2, 1, 1, 3)`, the selector parameter constraints `1 ≤ p ≤ k ≤ n`,
`1 ≤ d`, `1 ≤ w` hold and the ceiling formula of Corollary 3.4 (both repaired exponent `1 / w`
and verbatim exponent `1 / (w * (k - p + 1))`, which coincide at `p = k = 1`) evaluates to
`⌈3 - e ^ (1 / 3)⌉ = 2`, yet no `(1, 2, 1, 1, 3)`-selector of length `t = 2` exists. -/
theorem counterexample_cor_selBoundOnT_k_one :
    let k : ℕ := 1
    let n : ℕ := 2
    let d : ℕ := 1
    let p : ℕ := 1
    let w : ℕ := 3
    let t : ℕ := 2
    1 ≤ p ∧ p ≤ k ∧ k ≤ n ∧ 1 ≤ d ∧ 1 ≤ w ∧
      Nat.ceil
        (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
          ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
            (Real.exp 1 * (k.choose (p - 1) : ℝ) *
              ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) ^ (1 / (w : ℝ))) = t ∧
      Nat.ceil
        (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
          ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
            (Real.exp 1 * (k.choose (p - 1) : ℝ) *
              ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) ^
              (1 / ((w : ℝ) * ((k - p + 1 : ℕ) : ℝ)))) = t ∧
      ¬ ∃ M : Matrix (Fin t) (Fin n) Bool,
        IsWeightedRunlengthSelector k d p w M := by
  have hexp_lt : Real.exp 1 < (272 / 100 : ℝ) := by
    have h := Real.exp_one_lt_d9
    norm_num at h
    linarith
  have hrpow_eq : (Real.exp 1) ^ (1 / (3 : ℝ)) = Real.exp (1 / 3) := by
    rw [Real.exp_one_rpow]
  have hrpow_ge : (1 : ℝ) ≤ Real.exp (1 / 3) := by
    exact Real.one_le_exp (by norm_num)
  have hrpow_lt : Real.exp (1 / 3) < 2 := by
    rw [← hrpow_eq]
    have h8 : (8 : ℝ) ^ (1 / (3 : ℝ)) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h8]
    exact Real.rpow_lt_rpow (Real.exp_pos 1).le (by linarith) (by norm_num)
  have h10 : (1 : ℕ).choose 0 = 1 := by decide
  have h21 : (2 : ℕ).choose 1 = 2 := by decide
  have h11 : (1 : ℕ).choose 1 = 1 := by decide
  have hceil : Nat.ceil (3 - Real.exp (1 / 3)) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · norm_num; linarith
    · norm_num; linarith
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [show (1 : ℕ) - 1 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, h10, h21, h11]
    have h_eq :
        (((3 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) + (((3 : ℕ) : ℝ) - 1) / 2 +
          (((3 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) - (((3 : ℕ) : ℝ) - 1) / 2) *
            (Real.exp 1 * ((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) ^
              (1 / ((3 : ℕ) : ℝ)) =
          3 - Real.exp (1 / 3) := by
      norm_num [sub_eq_add_neg]
    rw [h_eq, hceil]
  · rw [show (1 : ℕ) - 1 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, h10, h21, h11]
    have h_eq :
        (((3 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) + (((3 : ℕ) : ℝ) - 1) / 2 +
          (((3 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) - (((3 : ℕ) : ℝ) - 1) / 2) *
            (Real.exp 1 * ((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) ^
              (1 / (((3 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ))) =
          3 - Real.exp (1 / 3) := by
      norm_num [sub_eq_add_neg]
    rw [h_eq, hceil]
  · rintro ⟨M, hM⟩
    have hwt : hammingWeight (colVec M (0 : Fin 2)) = 3 := hM.2 (0 : Fin 2)
    have hle : hammingWeight (colVec M (0 : Fin 2)) ≤ 2 := hammingWeight_le (colVec M (0 : Fin 2))
    omega

/-! ### Explicit upper bound on the length of `(k, n, d, p)`-selectors (Corollary 3.5) -/

/-- The function `x ↦ x ^ (1 / x)` on `(0, ∞)` attains its global maximum at `x = e`
(`main.tex` line 375). -/
theorem rpow_inv_self_le_exp_inv_exp {x : ℝ} (hx : 0 < x) :
    x ^ (1 / x) ≤ (Real.exp 1) ^ (1 / Real.exp 1) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos he_pos, Real.log_exp, one_mul,
    Real.exp_le_exp]
  have hlog_le : Real.log x ≤ x * (1 / Real.exp 1) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx he_pos)
    rw [Real.log_div hx.ne' he_pos.ne', Real.log_exp] at h1
    linarith [show x / Real.exp 1 = x * (1 / Real.exp 1) by ring]
  calc Real.log x * (1 / x) ≤ x * (1 / Real.exp 1) * (1 / x) :=
        mul_le_mul_of_nonneg_right hlog_le (by positivity)
    _ = 1 / Real.exp 1 := by field_simp [hx.ne']

/-! ### Application to two-stage group testing with runlength constraints (Section III-A) -/

/-- The syndrome vector `f : Fin t → Bool` obtained as the bitwise OR of the columns of `M`
indexed by a positive subset `P : Finset (Fin n)` (`main.tex` lines 382 and 389). -/
def syndromeVec {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (P : Finset (Fin n)) : Fin t → Bool :=
  fun i ↦ decide (∃ j ∈ P, M i j = true)

theorem syndromeVec_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (P : Finset (Fin n)) :
    syndromeVec M P = fun i ↦ decide (∃ j ∈ P, M i j = true) :=
  rfl

@[simp, grind =]
theorem syndromeVec_apply {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (P : Finset (Fin n)) (i : Fin t) :
    syndromeVec M P i = decide (∃ j ∈ P, M i j = true) :=
  rfl

theorem mem_supportFinset_syndromeVec {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (P : Finset (Fin n)) (i : Fin t) :
    i ∈ supportFinset (syndromeVec M P) ↔ ∃ j ∈ P, M i j = true := by
  simp

/-- The finite set of columns `j : Fin n` of `M` covered by a test outcome vector
`f : Fin t → Bool`, i.e., whose `true` positions are contained in the `true` positions of `f`
(`main.tex` lines 384 and 389). -/
def coveredCols {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (f : Fin t → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ supportFinset (colVec M j) ⊆ supportFinset f)

theorem coveredCols_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (f : Fin t → Bool) :
    coveredCols M f =
      Finset.univ.filter (fun j ↦ supportFinset (colVec M j) ⊆ supportFinset f) :=
  rfl

@[simp, grind =]
theorem mem_coveredCols {t n : ℕ} {M : Matrix (Fin t) (Fin n) Bool}
    {f : Fin t → Bool} {j : Fin n} :
    j ∈ coveredCols M f ↔ supportFinset (colVec M j) ⊆ supportFinset f := by
  simp [coveredCols_def]

/-- Every positive column `j ∈ P` is covered by the syndrome vector `syndromeVec M P`
(no false negatives in Stage 1). -/
theorem subset_coveredCols_syndromeVec {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) (P : Finset (Fin n)) :
    P ⊆ coveredCols M (syndromeVec M P) := by
  intro j hj
  rw [mem_coveredCols]
  intro i hi
  rw [mem_supportFinset_syndromeVec]
  exact ⟨j, hj, by simpa using mem_supportFinset.mp hi⟩

/-- **Verbatim Lemma 3.6 (`\label{lem:selectorList}`, `main.tex` lines 381–385)**: if `M` is a
`(k, n, d, p)`-selector with `k ≤ n` and `P` is a subset of at most `q ≤ p - 1` columns (with
`1 ≤ p`), then apart from `P`, at most `k - q - 1` columns of `M` are covered by the syndrome
vector `syndromeVec M P`. -/
theorem card_coveredCols_sdiff_le_sub {k d p q t n : ℕ}
    (hkn : k ≤ n) {M : Matrix (Fin t) (Fin n) Bool} (hM : IsRunlengthSelector k d p M)
    {P : Finset (Fin n)} (hPq : P.card ≤ q) (hqp : q ≤ p - 1) (hp1 : 1 ≤ p) :
    (coveredCols M (syndromeVec M P) \ P).card ≤ k - q - 1 := by
  have hM' := hM
  rw [isRunlengthSelector_iff] at hM'
  have hpk : p ≤ k := by
    have hkn_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hkn
    rcases Finset.exists_subset_card_eq hkn_univ with ⟨S₀, _, hS₀⟩
    exact le_trans (hM'.2 S₀ hS₀) (hS₀ ▸ card_isolatedColsIn_le M S₀)
  by_contra hgt
  have hge : k - q ≤ (coveredCols M (syndromeVec M P) \ P).card := by omega
  rcases Finset.exists_subset_card_eq hge with ⟨B₀, hB₀_sub, hB₀_card⟩
  have hdisj : Disjoint P B₀ :=
    Disjoint.mono_right hB₀_sub disjoint_sdiff_self_right
  have hPB₀_le : (P ∪ B₀).card ≤ k := by
    rw [Finset.card_union_of_disjoint hdisj, hB₀_card]
    omega
  rcases Finset.exists_superset_card_eq hPB₀_le (by simpa using hkn) with
    ⟨S, hPB₀_sub, hScard⟩
  have hiso_sub : isolatedColsIn M S ⊆ S \ B₀ := by
    intro c hc
    rw [mem_isolatedColsIn, isColIsolatedIn_iff] at hc
    rcases hc with ⟨hcS, i, hic_true, hic_false⟩
    rw [Finset.mem_sdiff]
    refine ⟨hcS, fun hcB₀ ↦ ?_⟩
    have hc_sdiff : c ∈ coveredCols M (syndromeVec M P) \ P := hB₀_sub hcB₀
    rw [Finset.mem_sdiff, mem_coveredCols] at hc_sdiff
    have hi_supp : i ∈ supportFinset (colVec M c) := by
      simpa using hic_true
    have hi_syn : i ∈ supportFinset (syndromeVec M P) := hc_sdiff.1 hi_supp
    rcases (mem_supportFinset_syndromeVec M P i).mp hi_syn with ⟨j, hjP, hij_true⟩
    have hjS : j ∈ S := hPB₀_sub (Finset.mem_union_left B₀ hjP)
    have hj_ne_c : j ≠ c := fun hEq ↦ hc_sdiff.2 (hEq ▸ hjP)
    have hij_false : M i j = false := hic_false j hjS hj_ne_c
    exact Bool.noConfusion (hij_true.symm.trans hij_false)
  have hB₀_sub_S : B₀ ⊆ S :=
    Finset.Subset.trans Finset.subset_union_right hPB₀_sub
  have hsdiff_card : (S \ B₀).card = q := by
    rw [Finset.card_sdiff_of_subset hB₀_sub_S, hScard, hB₀_card]
    omega
  have hp_le_q : p ≤ q :=
    hsdiff_card ▸ le_trans (hM'.2 S hScard) (Finset.card_le_card hiso_sub)
  omega

/-- Sharpened Lemma 3.6 (`\label{lem:selectorList}`, `main.tex` lines 381–385): if `M` is a
`(k, n, d, p)`-selector with `k ≤ n` and `P` is a subset of at most `q ≤ p - 1` columns (with
`1 ≤ p`), then the number of columns outside `P` covered by the syndrome vector `syndromeVec M P`
is at most `k - P.card - 1`. -/
theorem card_coveredCols_sdiff_le_of_isRunlengthSelector {k d p q t n : ℕ}
    (hkn : k ≤ n) {M : Matrix (Fin t) (Fin n) Bool} (hM : IsRunlengthSelector k d p M)
    {P : Finset (Fin n)} (hPq : P.card ≤ q) (hqp : q ≤ p - 1) (hp1 : 1 ≤ p) :
    (coveredCols M (syndromeVec M P) \ P).card ≤ k - P.card - 1 :=
  card_coveredCols_sdiff_le_sub hkn hM le_rfl (le_trans hPq hqp) hp1

/-- Exact-cardinality specialization of Lemma 3.6 (`\label{lem:selectorList}`, `main.tex`
lines 381–385) when `P.card = q`. -/
theorem card_coveredCols_sdiff_le_sub_of_card_eq {k d p q t n : ℕ}
    (hkn : k ≤ n) {M : Matrix (Fin t) (Fin n) Bool} (hM : IsRunlengthSelector k d p M)
    {P : Finset (Fin n)} (hPq : P.card = q) (hqp : q ≤ p - 1) (hp1 : 1 ≤ p) :
    (coveredCols M (syndromeVec M P) \ P).card ≤ k - q - 1 :=
  card_coveredCols_sdiff_le_sub hkn hM (le_of_eq hPq) hqp hp1

/-- Under the hypotheses of Lemma 3.6, the total number of columns covered by `syndromeVec M P`
(including `P` itself) is at most `k - 1`. -/
theorem card_coveredCols_le_of_isRunlengthSelector {k d p q t n : ℕ}
    (hkn : k ≤ n) {M : Matrix (Fin t) (Fin n) Bool} (hM : IsRunlengthSelector k d p M)
    {P : Finset (Fin n)} (hPq : P.card ≤ q) (hqp : q ≤ p - 1) (hp1 : 1 ≤ p) :
    (coveredCols M (syndromeVec M P)).card ≤ k - 1 := by
  have h_sdiff := card_coveredCols_sdiff_le_of_isRunlengthSelector hkn hM hPq hqp hp1
  have h_add :
      (coveredCols M (syndromeVec M P) \ P).card + P.card =
        (coveredCols M (syndromeVec M P)).card :=
    Finset.card_sdiff_add_card_eq_card (subset_coveredCols_syndromeVec M P)
  have hpk : p ≤ k := by
    rw [isRunlengthSelector_iff] at hM
    have hkn_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hkn
    rcases Finset.exists_subset_card_eq hkn_univ with ⟨S₀, _, hS₀⟩
    exact le_trans (hM.2 S₀ hS₀) (hS₀ ▸ card_isolatedColsIn_le M S₀)
  omega

/-- Correctness and test-count bounds for the two-stage group testing algorithm using a
`(2k, n, d, k + 1)`-selector `M` of length `t` (`main.tex` lines 387–394, Equation (21)):
for any positive set `P ⊆ Fin n` of size `P.card ≤ k` (with `1 ≤ k` and `2 * k ≤ n`):
1. `P ⊆ coveredCols M (syndromeVec M P)` (Stage 1 retains all true positives);
2. `(coveredCols M (syndromeVec M P)).card ≤ 2 * k - 1` and
   `(coveredCols M (syndromeVec M P)).card ≤ 2 * k` (Stage 1 leaves at most `2k` candidate items);
3. `(coveredCols M (syndromeVec M P)).filter (· ∈ P) = P` (Stage 2 individual testing of the
   candidate pool recovers `P` exactly);
4. `t + (coveredCols M (syndromeVec M P)).card ≤ t + 2 * k` (total number of tests across both
   stages is at most `t + 2k`). -/
theorem twoStage_candidate_pool_bounds {k d t n : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k ≤ n) {M : Matrix (Fin t) (Fin n) Bool}
    (hM : IsRunlengthSelector (2 * k) d (k + 1) M)
    {P : Finset (Fin n)} (hPk : P.card ≤ k) :
    P ⊆ coveredCols M (syndromeVec M P) ∧
      (coveredCols M (syndromeVec M P)).card ≤ 2 * k - 1 ∧
      (coveredCols M (syndromeVec M P)).card ≤ 2 * k ∧
      (coveredCols M (syndromeVec M P)).filter (· ∈ P) = P ∧
      t + (coveredCols M (syndromeVec M P)).card ≤ t + 2 * k := by
  have hsub : P ⊆ coveredCols M (syndromeVec M P) := subset_coveredCols_syndromeVec M P
  have hcard1 : (coveredCols M (syndromeVec M P)).card ≤ 2 * k - 1 :=
    card_coveredCols_le_of_isRunlengthSelector hkn hM hPk (by omega) (by omega)
  have hcard2 : (coveredCols M (syndromeVec M P)).card ≤ 2 * k := by omega
  have hfilter : (coveredCols M (syndromeVec M P)).filter (· ∈ P) = P := by
    ext j
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hj ↦ hsub hj
  exact ⟨hsub, hcard1, hcard2, hfilter, Nat.add_le_add_left hcard2 t⟩

/-- **Two-stage group testing total-test upper bound (`main.tex` lines 387–394, Equation (21)
`\label{eq:optsel}`)**: for all `1 ≤ k` and `2 * k ≤ n`, there exists a
`(2 * k, n, d, k + 1)`-selector `M : Matrix (Fin t) (Fin n) Bool` such that for every positive set
`P ⊆ Fin n` with `P.card ≤ k`, Stage 1 + Stage 2 recovers `P` using at most `t + 2 * k` tests, with
$$t + 2 k \le 2 d \ln\left(\frac{n}{k}\right)
  + \left(4 e^{3 + 1 / e} + 58\right) k \ln\left(\frac{n}{k}\right).$$ -/
theorem exists_twoStage_selector_bound {k d n : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    ∃ (t : ℕ) (M : Matrix (Fin t) (Fin n) Bool),
      IsRunlengthSelector (2 * k) d (k + 1) M ∧
      ((t + 2 * k : ℕ) : ℝ) ≤
        2 * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
          (4 * Real.exp (3 + 1 / Real.exp 1) + 58) * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ∧
      ∀ P : Finset (Fin n), P.card ≤ k →
        (coveredCols M (syndromeVec M P)).filter (· ∈ P) = P ∧
        t + (coveredCols M (syndromeVec M P)).card ≤ t + 2 * k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2k_le_n : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases hen2 : Real.exp 1 * ((2 * k : ℕ) : ℝ) ≤ (n : ℝ)
  · have hlog_ge_one : 1 ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hk_pos).mpr _)
      push_cast at hen2; linarith
    obtain ⟨t, ht_bound, M, hM⟩ :=
      exists_isRunlengthSelector_explicit_bound (k := 2 * k) (d := d) (p := k + 1) (n := n)
        (by omega) (by omega) hkn hen2
    refine ⟨t, M, hM, ?_, fun P hPk ↦ (twoStage_candidate_pool_bounds hk hkn hM hPk).2.2.2⟩
    have hlog2_le : Real.log ((n : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
      apply Real.log_le_log (by positivity)
      push_cast; exact div_le_div_of_nonneg_left hn_pos.le hk_pos (by linarith)
    have hden_eq : ((2 * k : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    have ht_rew :
        (t : ℝ) ≤
          (2 * (d : ℝ) + (4 * Real.exp (3 + 1 / Real.exp 1) + 56) * (k : ℝ)) *
            Real.log ((n : ℝ) / ((2 * k : ℕ) : ℝ)) := by
      rw [hden_eq] at ht_bound
      have h1 : (d : ℝ) * ((2 * k : ℕ) : ℝ) / (k : ℝ) = 2 * (d : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      have h2 : Real.exp (3 + 1 / Real.exp 1) * ((2 * k : ℕ) : ℝ) ^ 2 / (k : ℝ) =
          4 * Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      have h3 : 28 * ((2 * k : ℕ) : ℝ) = 56 * (k : ℝ) := by push_cast; ring
      rw [h1, h2, h3] at ht_bound
      linarith
    have ht_le :
        (t : ℝ) ≤
          2 * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
            (4 * Real.exp (3 + 1 / Real.exp 1) + 56) * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog2_le (by positivity :
        0 ≤ 2 * (d : ℝ) + (4 * Real.exp (3 + 1 / Real.exp 1) + 56) * (k : ℝ))
      linarith
    have h2k_le : 2 * (k : ℝ) ≤ 2 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_left hlog_ge_one (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    push_cast; linarith
  · have hn_lt : (n : ℝ) < 2 * Real.exp 1 * (k : ℝ) := by push_cast at hen2; linarith
    have hexp_le : Real.exp 1 ≤ Real.exp (3 + 1 / Real.exp 1) :=
      Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ 1 / Real.exp 1 by positivity])
    have hlog_gt_half : (1 / 2 : ℝ) < Real.log ((n : ℝ) / (k : ℝ)) := by
      have h1 : (1 / 2 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9; norm_num at h; linarith
      exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) ((le_div_iff₀ hk_pos).mpr h2k_le_n))
    have hsc :=
      (isWeightedRunlengthSuperimposedCode_idBoolMatrix (2 * k) n d).isRunlengthSuperimposedCode
    have hM : IsRunlengthSelector (2 * k) d (k + 1) (idBoolMatrix n) :=
      (isRunlengthSelector_self_iff_isRunlengthSuperimposedCode.mpr hsc).anti_p (by omega)
    refine ⟨n, idBoolMatrix n, hM, ?_,
      fun P hPk ↦ (twoStage_candidate_pool_bounds hk hkn hM hPk).2.2.2⟩
    have hnk_le : ((n + 2 * k : ℕ) : ℝ) ≤
        ((4 * Real.exp (3 + 1 / Real.exp 1) + 58) * (k : ℝ)) * (1 / 2) := by push_cast; nlinarith
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hlog_gt_half)
      (by positivity : 0 ≤ (4 * Real.exp (3 + 1 / Real.exp 1) + 58) * (k : ℝ))
    have h2 : 0 ≤ 2 * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by positivity
    linarith

/-- Existential big-`O` form of Equation (21) (`\label{eq:optsel}`, `main.tex` line 393): there
exists an absolute constant `C > 0` (`C = 4 * e ^ (3 + 1 / e) + 58`) such that for all `1 ≤ k`
and `2 * k ≤ n`, two-stage group testing with a `(2 * k, n, d, k + 1)`-selector recovers every
positive set `P` of size `≤ k` using at most `2 * d * ln(n / k) + C * k * ln(n / k)` total
tests. -/
theorem exists_twoStage_selector_bound_bigo :
    ∃ C : ℝ, 0 < C ∧ ∀ {k d n : ℕ},
      1 ≤ k → 2 * k ≤ n →
      ∃ (t : ℕ) (M : Matrix (Fin t) (Fin n) Bool),
        IsRunlengthSelector (2 * k) d (k + 1) M ∧
        ((t + 2 * k : ℕ) : ℝ) ≤
          2 * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
            C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ∧
        ∀ P : Finset (Fin n), P.card ≤ k →
          (coveredCols M (syndromeVec M P)).filter (· ∈ P) = P ∧
          t + (coveredCols M (syndromeVec M P)).card ≤ t + 2 * k :=
  ⟨4 * Real.exp (3 + 1 / Real.exp 1) + 58, by positivity,
    fun hk hkn ↦ exists_twoStage_selector_bound hk hkn⟩

/-! ### Concrete intended-domain non-vacuity witnesses (`t < n`) -/

private lemma exp_one_lt_272_100 : Real.exp 1 < 272 / 100 := by
  have h := Real.exp_one_lt_d9; norm_num at h; linarith

private lemma nat_sub_cast_eq {a b c : ℕ} (hba : b ≤ a) (h : a - b = c) :
    (a : ℝ) - (b : ℝ) = (c : ℝ) := by
  have h' : ((a - b : ℕ) : ℝ) = (c : ℝ) := congrArg Nat.cast h
  rwa [Nat.cast_sub hba] at h'

/-- Concrete intended-domain non-vacuity witness (`t = 26 < 100 = n`) for Section II: at
`(k, n, d, w, t) = (2, 100, 1, 10, 26)`, the parameter and Lovász Local Lemma hypotheses of
Theorem 2.7 (`exists_isWeightedRunlengthSuperimposedCode_of_lll_bound`), Corollary 2.9
(`weightedSuperimposedBoundReal`), Corollary 2.10 (`exists_isRunlengthSuperimposedCode_impBound2`),
and Theorem 2.11 (`exists_isRunlengthSuperimposedCode_olgicaThm`) are jointly satisfied and yield
a `(2, 100, 1, 10)`-superimposed code of length `26 < 100`. -/
theorem nonvacuity_superimposed_lll_and_bounds :
    let k : ℕ := 2
    let n : ℕ := 100
    let d : ℕ := 1
    let w : ℕ := 10
    let t : ℕ := 26
    2 ≤ k ∧ k ≤ n ∧ 1 ≤ d ∧ 2 ≤ w ∧ t < n ∧
      Real.exp 1 * (k : ℝ) ≤ (n : ℝ) ∧
      ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ) ∧
      Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1 ∧
      weightedSuperimposedBoundReal k n d w ≤ (t : ℝ) ∧
      (∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M) ∧
      (∃ t₁ : ℕ, corImpBound2MainTerm k n d + explicitBoundO1Const ≤ (t₁ : ℝ) ∧
        ∃ M₁ : Matrix (Fin t₁) (Fin n) Bool, IsRunlengthSuperimposedCode k d M₁) ∧
      (∃ t₂ : ℕ, olgicaThmMainTerm k n d + explicitBoundO1Const ≤ (t₂ : ℝ) ∧
        ∃ M₂ : Matrix (Fin t₂) (Fin n) Bool, IsRunlengthSuperimposedCode k d M₂) := by
  dsimp only
  have hexp_lt := exp_one_lt_272_100
  have hen : Real.exp 1 * ((2 : ℕ) : ℝ) ≤ ((100 : ℕ) : ℝ) := by
    norm_num only [Nat.cast_ofNat]; linarith
  have hchoose_diff :
      ((100 : ℕ).choose 2 : ℝ) - (((100 - 2 : ℕ).choose 2 : ℕ) : ℝ) = 197 := by
    simpa only [Nat.cast_ofNat] using
      nat_sub_cast_eq (by decide) (by decide : (100 : ℕ).choose 2 - (100 - 2).choose 2 = 197)
  have hlll :
      Real.exp 1 * ((2 : ℕ) : ℝ) *
        (((100 : ℕ).choose 2 : ℝ) - (((100 - 2 : ℕ).choose 2 : ℕ) : ℝ)) *
        ((((10 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) - (((10 : ℕ) : ℝ) - 1) / 2) /
          (((26 : ℕ) : ℝ) - (((10 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) -
            (((10 : ℕ) : ℝ) - 1) / 2)) ^ 10 ≤ 1 := by
    norm_num only [Nat.cast_ofNat]; rw [hchoose_diff]
    have h1 := mul_le_mul_of_nonneg_right
      (show Real.exp 1 * 2 * 197 ≤ (272 / 100 : ℝ) * 2 * 197 by linarith)
      (show (0 : ℝ) ≤
        ((10 * (2 - 1) - (10 - 1) / 2) / (26 - (10 - 1) * 1 - (10 - 1) / 2)) ^ 10 by norm_num)
    linarith [show (272 / 100 : ℝ) * 2 * 197 *
      ((10 * (2 - 1) - (10 - 1) / 2) / (26 - (10 - 1) * 1 - (10 - 1) / 2)) ^ 10 ≤ 1 by norm_num]
  have hbound_le : weightedSuperimposedBoundReal 2 100 1 10 ≤ ((26 : ℕ) : ℝ) := by
    rw [weightedSuperimposedBoundReal_def]; norm_num only [Nat.cast_ofNat]
    let C₂ : ℝ :=
      Real.exp 1 * 2 * (((100 : ℕ).choose 2 : ℝ) - (((100 - 2 : ℕ).choose 2 : ℕ) : ℝ))
    have hC₂_pos : 0 < C₂ := by dsimp [C₂]; rw [hchoose_diff]; positivity
    have hrpow_le :
        (min (100 * (((100 - 1 : ℕ).choose (2 - 1) : ℕ) : ℝ)) C₂) ^ (1 / (10 : ℝ)) ≤
          C₂ ^ (1 / (10 : ℝ)) :=
      Real.rpow_le_rpow (le_min (by positivity) hC₂_pos.le) (min_le_right _ _) (by norm_num)
    have hC₂_rpow_le : C₂ ^ (1 / (10 : ℝ)) ≤ (25 / 11 : ℝ) := by
      have hpow10 : (C₂ ^ (1 / (10 : ℝ))) ^ 10 ≤ (25 / 11 : ℝ) ^ 10 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC₂_pos.le]
        simp only [Nat.cast_ofNat, one_div_mul_cancel (by norm_num : (10 : ℝ) ≠ 0), Real.rpow_one]
        dsimp [C₂]; rw [hchoose_diff]; linarith
      by_contra hgt; push Not at hgt
      linarith [pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 25 / 11) (by norm_num : 10 ≠ 0)]
    have h2 := mul_le_mul_of_nonneg_left (hrpow_le.trans hC₂_rpow_le)
      (by norm_num : (0 : ℝ) ≤ 10 * (2 - 1) - (10 - 1) / 2)
    dsimp only [C₂] at h2; linarith
  refine ⟨le_rfl, by decide, le_rfl, by decide, by decide, hen, by norm_num, hlll, hbound_le,
    exists_isWeightedRunlengthSuperimposedCode_of_lll_bound
      (k := 2) (n := 100) (d := 1) (w := 10) (t := 26) le_rfl (by decide) (by decide)
      (by norm_num) hlll,
    ⟨_, Nat.le_ceil _, exists_isRunlengthSuperimposedCode_impBound2
      (k := 2) (n := 100) (d := 1) le_rfl le_rfl hen (Nat.le_ceil _)⟩,
    ⟨_, Nat.le_ceil _, exists_isRunlengthSuperimposedCode_olgicaThm
      (k := 2) (n := 100) (d := 1) le_rfl le_rfl hen (Nat.le_ceil _)⟩⟩

/-- Concrete intended-domain non-vacuity witness (`t = 65 < 100 = n`) for Section III: at
`(k, n, d, p, w, t) = (3, 100, 1, 2, 10, 65)`, the parameter and Lovász Local Lemma hypotheses of
Theorem 3.3 (`exists_isWeightedRunlengthSelector_of_lll_bound`), Corollary 3.4
(`exists_isWeightedRunlengthSelector_ceil_bound`), Corollary 3.5
(`exists_isRunlengthSelector_explicit_bound`), Lemma 3.6 (`card_coveredCols_sdiff_le_sub`), and
two-stage group testing (`exists_twoStage_selector_bound`, Equation (21)) are jointly satisfied
and yield a `(3, 100, 1, 2, 10)`-selector of length `65 < 100`. -/
theorem nonvacuity_selectors_and_twoStage :
    let k : ℕ := 3
    let n : ℕ := 100
    let d : ℕ := 1
    let p : ℕ := 2
    let w : ℕ := 10
    let t : ℕ := 65
    let k₀ : ℕ := 1
    1 ≤ p ∧ p ≤ k ∧ k ≤ n ∧ 2 ≤ k ∧ 1 ≤ d ∧ 1 ≤ w ∧ t < n ∧
      Real.exp 1 * (k : ℝ) ≤ (n : ℝ) ∧
      ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ) ∧
      Real.exp 1 * (k.choose (p - 1) : ℝ) *
        ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1 ∧
      (∃ M : Matrix (Fin t) (Fin n) Bool,
        IsWeightedRunlengthSelector k d p w M ∧
        ∀ P : Finset (Fin n), P.card ≤ 1 →
          (coveredCols M (syndromeVec M P) \ P).card ≤ k - 1 - 1) ∧
      (∃ t₁ : ℕ,
        (t₁ : ℝ) ≤
          (d : ℝ) * (k : ℝ) / ((k : ℝ) - (p : ℝ) + 1) * Real.log ((n : ℝ) / (k : ℝ)) +
            Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
              Real.log ((n : ℝ) / (k : ℝ)) +
            28 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ∧
        ∃ M₁ : Matrix (Fin t₁) (Fin n) Bool, IsRunlengthSelector k d p M₁) ∧
      (∃ (t₂ : ℕ) (M₂ : Matrix (Fin t₂) (Fin n) Bool),
        IsRunlengthSelector (2 * k₀) d (k₀ + 1) M₂ ∧
        ((t₂ + 2 * k₀ : ℕ) : ℝ) ≤
          2 * (d : ℝ) * Real.log ((n : ℝ) / (k₀ : ℝ)) +
            (4 * Real.exp (3 + 1 / Real.exp 1) + 58) * (k₀ : ℝ) *
              Real.log ((n : ℝ) / (k₀ : ℝ)) ∧
        ∀ P : Finset (Fin n), P.card ≤ k₀ →
          (coveredCols M₂ (syndromeVec M₂ P)).filter (· ∈ P) = P ∧
          t₂ + (coveredCols M₂ (syndromeVec M₂ P)).card ≤ t₂ + 2 * k₀) := by
  dsimp only
  have hexp_lt := exp_one_lt_272_100
  have hen : Real.exp 1 * ((3 : ℕ) : ℝ) ≤ ((100 : ℕ) : ℝ) := by
    norm_num only [Nat.cast_ofNat]; linarith
  have hchoose_p : ((3 : ℕ).choose (2 - 1) : ℝ) = 3 := by
    exact_mod_cast (by decide : (3 : ℕ).choose (2 - 1) = 3)
  have hchoose_diff :
      ((100 : ℕ).choose 3 : ℝ) - (((100 - 3 : ℕ).choose 3 : ℕ) : ℝ) = 14260 := by
    simpa only [Nat.cast_ofNat] using
      nat_sub_cast_eq (by decide) (by decide : (100 : ℕ).choose 3 - (100 - 3).choose 3 = 14260)
  have hlll :
      Real.exp 1 * ((3 : ℕ).choose (2 - 1) : ℝ) *
        (((100 : ℕ).choose 3 : ℝ) - (((100 - 3 : ℕ).choose 3 : ℕ) : ℝ)) *
        ((((10 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) - (((10 : ℕ) : ℝ) - 1) / 2) /
          (((65 : ℕ) : ℝ) - (((10 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) -
            (((10 : ℕ) : ℝ) - 1) / 2)) ^ 10 ≤ 1 := by
    norm_num only [Nat.cast_ofNat]; rw [hchoose_p, hchoose_diff]
    have h1 := mul_le_mul_of_nonneg_right
      (show Real.exp 1 * 3 * 14260 ≤ (272 / 100 : ℝ) * 3 * 14260 by linarith)
      (show (0 : ℝ) ≤
        ((10 * (3 - 1) - (10 - 1) / 2) / (65 - (10 - 1) * 1 - (10 - 1) / 2)) ^ 10 by norm_num)
    linarith [show (272 / 100 : ℝ) * 3 * 14260 *
      ((10 * (3 - 1) - (10 - 1) / 2) / (65 - (10 - 1) * 1 - (10 - 1) / 2)) ^ 10 ≤ 1 by norm_num]
  refine ⟨by decide, by decide, by decide, by decide, le_rfl, by decide, by decide,
    hen, by norm_num, hlll, ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := exists_isWeightedRunlengthSelector_of_lll_bound
      (k := 3) (d := 1) (p := 2) (w := 10) (t := 65) (n := 100)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hlll
    exact ⟨M, hM, fun P hP ↦
      card_coveredCols_sdiff_le_sub (by decide) hM.isRunlengthSelector hP (by decide) (by decide)⟩
  · exact exists_isRunlengthSelector_explicit_bound
      (k := 3) (d := 1) (p := 2) (n := 100) (by decide) (by decide) (by decide) hen
  · exact exists_twoStage_selector_bound (k := 1) (d := 1) (n := 100) (by decide) (by decide)

end Papers.arxiv_2208_14066

end

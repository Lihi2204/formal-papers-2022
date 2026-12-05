module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyang Liu, Xiantao Xiao, Liwei Zhang,
   "Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization",
   arXiv:2205.09571, https://arxiv.org/abs/2205.09571. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic

/-!
# Delayed-Difference and Deterministic Drift Bounds

Formalizes the elementary real-sequence bounds used in the dual-multiplier stability and regret
analysis of the delayed modified augmented Lagrangian method, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_09571.delayed_diff_sum_le_on`,
  `Papers.arxiv_2205_09571.delayed_diff_sum_le`:
  telescoping upper bound $(\tau + 1) W$ on delayed forward differences
  $\sum_{l=0}^{s-1} (w_{t - \tau + l} - w_{t + l + 1})$ for bounded nonnegative sequences.
- `Papers.arxiv_2205_09571.drift_bound_finite_sharp`,
  `Papers.arxiv_2205_09571.drift_bound_finite`:
  sharp deterministic bound $Z_k < \theta + t_0 \delta_{\max}$ and logarithmic-form bound on
  any finite prefix $k \leq N$ under $Z_0 = 0$, $1$-step Lipschitz control, and $t_0$-step
  negative drift above $\theta$.
- `Papers.arxiv_2205_09571.drift_bound_seq_sharp`,
  `Papers.arxiv_2205_09571.drift_bound_seq`:
  repaired global sequence drift bounds quantified over all $t \in \mathbb{N}$ (including
  $t = 0$).
- `Papers.arxiv_2205_09571.erratum_drift_lemma_one_based_index`:
  concrete nonnegative counterexample showing that quantifying the step and drift hypotheses only
  over $t \geq 1$ leaves $Z_1 - Z_0$ unconstrained and invalidates the bound at $t = 1$.

## Source correspondence

- `delayed_diff_sum_le`: Section 3.3, `\label{lem:aux}` of `TVOCO_LXZ_arxiv.tex`.
- `drift_bound_seq`: Appendix, repaired `\label{lem:l7}` of `TVOCO_LXZ_arxiv.tex`.
- `erratum_drift_lemma_one_based_index`: counterexample to the $1$-based indexing in
  `\label{lem:l7}`.

## Formalization Notes

In the compiled appendix of `TVOCO_LXZ_arxiv.tex`, the step-size bound
$\lvert Z_{t+1} - Z_t \rvert \leq \delta_{\max}$ and conditional $t_0$-step drift bound are
quantified only over $t \in \{1, 2, \ldots\}$ while assuming $Z_0 = 0$. This leaves $Z_1 - Z_0$
unconstrained, so the claimed bound fails at $t = 1$ (witnessed by
`erratum_drift_lemma_one_based_index`). Quantifying the hypotheses over all $t \in \mathbb{N}$
(i.e. $t \geq 0$) yields `drift_bound_seq` (and the sharper deterministic bound
`drift_bound_seq_sharp`).
-/

@[expose] public section

namespace Papers.arxiv_2205_09571

/-! ### Delayed-difference telescoping bound -/

/-- Telescoping bound on delayed forward differences for a sequence that is nonnegative and
bounded by `W` on the index interval `[t - τ, t + s]`. -/
theorem delayed_diff_sum_le_on {w : ℕ → ℝ} {W : ℝ} {τ t s : ℕ} (hτt : τ ≤ t)
    (hw_nn : ∀ k, t - τ ≤ k → k ≤ t + s → 0 ≤ w k)
    (hw_le : ∀ k, t - τ ≤ k → k ≤ t + s → w k ≤ W) :
    ∑ l ∈ Finset.range s, (w (t - τ + l) - w (t + l + 1)) ≤ ((τ : ℝ) + 1) * W := by
  have hW_nn : 0 ≤ W :=
    (hw_nn (t - τ) le_rfl (by omega)).trans (hw_le (t - τ) le_rfl (by omega))
  by_cases hs : s ≤ τ + 1
  · calc
      ∑ l ∈ Finset.range s, (w (t - τ + l) - w (t + l + 1))
          ≤ ∑ _ ∈ Finset.range s, W := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hls : l < s := Finset.mem_range.mp hl
            have h1 : w (t - τ + l) ≤ W := hw_le (t - τ + l) (by omega) (by omega)
            have h2 : 0 ≤ w (t + l + 1) := hw_nn (t + l + 1) (by omega) (by omega)
            linarith
      _ = (s : ℝ) * W := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((τ : ℝ) + 1) * W := by
            have hs' : (s : ℝ) ≤ (τ : ℝ) + 1 := by exact_mod_cast hs
            exact mul_le_mul_of_nonneg_right hs' hW_nn
  · have hlt : τ + 1 ≤ s := by omega
    have hsplit_add : s = (τ + 1) + (s - (τ + 1)) := by omega
    have hsplit_sub : s = (s - (τ + 1)) + (τ + 1) := by omega
    have hpos :
        ∑ l ∈ Finset.range s, w (t - τ + l) =
          (∑ l ∈ Finset.range (τ + 1), w (t - τ + l)) +
            ∑ l ∈ Finset.range (s - (τ + 1)), w (t + l + 1) := by
      conv_lhs => rw [hsplit_add, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      omega
    have hneg :
        ∑ l ∈ Finset.range (s - (τ + 1)), w (t + l + 1) ≤
          ∑ l ∈ Finset.range s, w (t + l + 1) := by
      conv_rhs => rw [hsplit_sub, Finset.sum_range_add]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun l hl ↦ ?_)
      have hls : l < τ + 1 := Finset.mem_range.mp hl
      exact hw_nn (t + (s - (τ + 1) + l) + 1) (by omega) (by omega)
    have hτsum : ∑ l ∈ Finset.range (τ + 1), w (t - τ + l) ≤ ((τ : ℝ) + 1) * W := by
      calc
        ∑ l ∈ Finset.range (τ + 1), w (t - τ + l)
            ≤ ∑ _ ∈ Finset.range (τ + 1), W := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              have hlτ : l < τ + 1 := Finset.mem_range.mp hl
              exact hw_le (t - τ + l) (by omega) (by omega)
        _ = ((τ : ℝ) + 1) * W := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hpos]
    linarith

/-- Telescoping bound on delayed forward differences for a globally nonnegative sequence bounded
above by `W`. -/
theorem delayed_diff_sum_le {w : ℕ → ℝ} {W : ℝ} {τ t s : ℕ} (hτt : τ ≤ t)
    (hw_nn : ∀ k, 0 ≤ w k) (hw_le : ∀ k, w k ≤ W) :
    ∑ l ∈ Finset.range s, (w (t - τ + l) - w (t + l + 1)) ≤ ((τ : ℝ) + 1) * W :=
  delayed_diff_sum_le_on hτt (fun k _ _ ↦ hw_nn k) (fun k _ _ ↦ hw_le k)

/-! ### Deterministic drift bounds -/

private lemma step_sum_bound {Z : ℕ → ℝ} {N : ℕ} {δmax : ℝ}
    (hstep : ∀ k < N, |Z (k + 1) - Z k| ≤ δmax) :
    ∀ a m : ℕ, a + m ≤ N → Z (a + m) ≤ Z a + (m : ℝ) * δmax := by
  intro a m hm
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : Z (a + m) ≤ Z a + (m : ℝ) * δmax := ih (by omega)
      have h2 : Z (a + m + 1) - Z (a + m) ≤ δmax :=
        (le_abs_self _).trans (hstep (a + m) (by omega))
      rw [← Nat.add_assoc]
      push_cast
      linarith

/-- Sharp finite-prefix deterministic drift bound: if `Z 0 = 0`, single-step increments on
`[0, N)` are bounded in absolute value by `δmax > 0`, and `Z` decreases by at least `t₀ * ζ > 0`
over `t₀` steps whenever `Z k ≥ θ > 0` and `k + t₀ ≤ N`, then `Z k < θ + t₀ * δmax` for all
`k ≤ N`. -/
theorem drift_bound_finite_sharp {Z : ℕ → ℝ} {N t₀ : ℕ} {θ δmax ζ : ℝ}
    (hZ0 : Z 0 = 0) (ht₀ : 0 < t₀) (hθ : 0 < θ) (hδ : 0 < δmax) (hζ0 : 0 < ζ)
    (hstep : ∀ k < N, |Z (k + 1) - Z k| ≤ δmax)
    (hdrift : ∀ k, k + t₀ ≤ N → θ ≤ Z k → Z (k + t₀) - Z k ≤ -(t₀ : ℝ) * ζ) :
    ∀ k ≤ N, Z k < θ + (t₀ : ℝ) * δmax := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hkN
      by_cases hkt₀ : k < t₀
      · have hk_step : Z k ≤ Z 0 + (k : ℝ) * δmax := by
          simpa using step_sum_bound hstep 0 k (by omega)
        have hkt₀' : (k : ℝ) < (t₀ : ℝ) := by exact_mod_cast hkt₀
        have hmul : (k : ℝ) * δmax < (t₀ : ℝ) * δmax := mul_lt_mul_of_pos_right hkt₀' hδ
        linarith
      · have hle_t₀ : t₀ ≤ k := Nat.le_of_not_lt hkt₀
        set k' : ℕ := k - t₀
        have hk'_lt : k' < k := by omega
        have hk'_add : k' + t₀ = k := by omega
        have hk'_bound : Z k' < θ + (t₀ : ℝ) * δmax := ih k' hk'_lt (by omega)
        by_cases hθk' : θ ≤ Z k'
        · have hd := hdrift k' (by omega) hθk'
          have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht₀
          have hdrop : 0 < (t₀ : ℝ) * ζ := mul_pos ht₀_pos hζ0
          rw [← hk'_add]
          linarith
        · have hstep_t₀ : Z (k' + t₀) ≤ Z k' + (t₀ : ℝ) * δmax :=
            step_sum_bound hstep k' t₀ (by omega)
          rw [← hk'_add]
          linarith

/-- Finite-prefix deterministic drift bound in the logarithmic form used in the dual-multiplier
analysis. -/
theorem drift_bound_finite {Z : ℕ → ℝ} {N t₀ : ℕ} {θ δmax ζ : ℝ}
    (hZ0 : Z 0 = 0) (ht₀ : 0 < t₀) (hθ : 0 < θ) (hδ : 0 < δmax) (hζ0 : 0 < ζ)
    (hζδ : ζ ≤ δmax)
    (hstep : ∀ k < N, |Z (k + 1) - Z k| ≤ δmax)
    (hdrift : ∀ k, k + t₀ ≤ N → θ ≤ Z k → Z (k + t₀) - Z k ≤ -(t₀ : ℝ) * ζ) :
    ∀ k ≤ N,
      Z k ≤ θ + (t₀ : ℝ) * δmax +
        (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) := by
  intro k hkN
  have hsharp : Z k < θ + (t₀ : ℝ) * δmax :=
    drift_bound_finite_sharp hZ0 ht₀ hθ hδ hζ0 hstep hdrift k hkN
  have hζ_sq_pos : 0 < ζ ^ 2 := sq_pos_of_pos hζ0
  have hζ_sq_le : ζ ^ 2 ≤ δmax ^ 2 := by nlinarith
  have hone_le_ratio : 1 ≤ 8 * δmax ^ 2 / ζ ^ 2 := by
    rw [le_div_iff₀ hζ_sq_pos]
    linarith
  have hlog_nn : 0 ≤ Real.log (8 * δmax ^ 2 / ζ ^ 2) := Real.log_nonneg hone_le_ratio
  have hcoeff_nn : 0 ≤ (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) := by positivity
  have hrem_nn :
      0 ≤ (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) :=
    mul_nonneg hcoeff_nn hlog_nn
  linarith

/-- Sharp global deterministic drift bound for sequences indexed by `t : ℕ`, with step and drift
hypotheses quantified over all `t : ℕ` (including `t = 0`). -/
theorem drift_bound_seq_sharp {Z : ℕ → ℝ} {t₀ : ℕ} {θ δmax ζ : ℝ}
    (hZ0 : Z 0 = 0) (ht₀ : 0 < t₀) (hθ : 0 < θ) (hδ : 0 < δmax) (hζ0 : 0 < ζ)
    (hstep : ∀ t : ℕ, |Z (t + 1) - Z t| ≤ δmax)
    (hdrift : ∀ t : ℕ, θ ≤ Z t → Z (t + t₀) - Z t ≤ -(t₀ : ℝ) * ζ) :
    ∀ t : ℕ, Z t < θ + (t₀ : ℝ) * δmax := fun t ↦
  drift_bound_finite_sharp hZ0 ht₀ hθ hδ hζ0 (fun k _ ↦ hstep k)
    (fun k _ hk ↦ hdrift k hk) t le_rfl

/-- Repaired global deterministic drift bound in logarithmic form for sequences indexed by
`t : ℕ`, quantifying the step and drift hypotheses over all `t : ℕ` (including `t = 0`). -/
theorem drift_bound_seq {Z : ℕ → ℝ} {t₀ : ℕ} {θ δmax ζ : ℝ}
    (hZ0 : Z 0 = 0) (ht₀ : 0 < t₀) (hθ : 0 < θ) (hδ : 0 < δmax) (hζ0 : 0 < ζ)
    (hζδ : ζ ≤ δmax)
    (hstep : ∀ t : ℕ, |Z (t + 1) - Z t| ≤ δmax)
    (hdrift : ∀ t : ℕ, θ ≤ Z t → Z (t + t₀) - Z t ≤ -(t₀ : ℝ) * ζ) :
    ∀ t : ℕ,
      Z t ≤ θ + (t₀ : ℝ) * δmax +
        (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) := fun t ↦
  drift_bound_finite hZ0 ht₀ hθ hδ hζ0 hζδ (fun k _ ↦ hstep k)
    (fun k _ hk ↦ hdrift k hk) t le_rfl

/-! ### Counterexample to 1-based indexing of the drift lemma -/

/-- Counterexample showing that if the step and drift hypotheses are quantified only over
`t ≥ 1` while keeping `Z 0 = 0`, then `Z 1 - Z 0` is unconstrained and the claimed drift bound
can fail at `t = 1` even for a nonnegative sequence with finite support. -/
theorem erratum_drift_lemma_one_based_index :
    ∃ (Z : ℕ → ℝ) (t₀ : ℕ) (θ δmax ζ : ℝ),
      Z 0 = 0 ∧ (∀ t : ℕ, 0 ≤ Z t) ∧ 0 < t₀ ∧ 0 < θ ∧ 0 < δmax ∧ 0 < ζ ∧ ζ ≤ δmax ∧
        (∀ t : ℕ, 1 ≤ t → |Z (t + 1) - Z t| ≤ δmax) ∧
        (∀ t : ℕ, 1 ≤ t → θ ≤ Z t → Z (t + t₀) - Z t ≤ -(t₀ : ℝ) * ζ) ∧
        ∃ t : ℕ, 1 ≤ t ∧
          θ + (t₀ : ℝ) * δmax +
            (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) < Z t := by
  let Z : ℕ → ℝ := fun t ↦ if t = 0 then 0 else if t ≤ 100 then 101 - (t : ℝ) else 0
  refine ⟨Z, 1, 1, 1, 1, rfl, ?_, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ⟨1, by decide, ?_⟩⟩
  · intro t
    dsimp [Z]
    split_ifs with h0 h100
    · norm_num
    · have ht : (t : ℝ) ≤ 100 := by exact_mod_cast h100
      linarith
    · norm_num
  · intro t ht1
    dsimp [Z]
    split_ifs <;> try omega
    · push_cast
      ring_nf
      norm_num
    · have ht : t = 100 := by omega
      subst ht
      norm_num
    · norm_num
  · intro t ht1 hθt
    dsimp [Z] at hθt ⊢
    split_ifs at hθt ⊢ <;> try omega
    · push_cast
      linarith
    · have ht : t = 100 := by omega
      subst ht
      norm_num
    · linarith
  · have hZ1 : Z 1 = 100 := by norm_num [Z]
    have hlog : Real.log 8 < 8 - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 8) (by norm_num)
    rw [hZ1]
    norm_num
    linarith

end Papers.arxiv_2205_09571

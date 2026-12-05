/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14292.AdaptiveDescent

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Convergence Rate of Fed-EF-AMS (Theorem 3 and Corollary 1 Part 2)

Formalization of the convergence rate of Fed-EF-AMS (`\label{theo:rate AMS}`, Appendix
`\ref{app sec:AMS}`) and its tuned step-size rate (`\label{coro:rates}`, Part 2) from Xiaoyun Li
and Ping Li (*Analysis of Error Feedback in Federated Non-Convex Optimization with Biased
Compression*, `arXiv:2211.14292v1`):

- **Theorem 3**: `fedEfAms_convergence` (sharp for all $\epsilon > 0$) and
  `fedEfAms_convergence_eps_le_one` (matching the simplified display under $\epsilon \le 1$);
  `AmsWitnesses.exists_fedEfAms_large_eps_counterexample` witnesses necessity of $\epsilon \le 1$
  when omitting $\sqrt{\epsilon}$ from the initialization term.
- **Corollary 1 Part 2**: `fedEfAms_coro_rate` (non-asymptotic rate under
  $\epsilon \le 1$, gradient threshold $T \ge \Omega((G/L)^2)$, and
  $\eta_l = \frac{\sqrt{\epsilon}}{8 K L \sqrt{T} M_{\mathrm{ams}}}$) and
  `fedEfAms_coro_rate_large_T` (recovering the exact three-term display under the large-$T$
  absorption threshold $\sqrt{K n}\,(C_1 + 2) G^2 d \le \sigma^2 \sqrt{\epsilon T}$);
  `AmsWitnesses.exists_fedEfAms_coro_large_eps_counterexample` refutes literal `arxiv.tex:419,425`.

## Main declarations

- **Convergence rates**: `fedEfAms_convergence`, `fedEfAms_convergence_eps_le_one`,
  `fedEfAms_coro_rate`, `fedEfAms_coro_rate_large_T`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{theo:rate AMS}` & `\label{app sec:AMS}`: `fedEfAms_convergence`,
  `fedEfAms_convergence_eps_le_one`.
- `\label{coro:rates}` (Fed-EF-AMS): `fedEfAms_coro_rate`, `fedEfAms_coro_rate_large_T`.

## Formalization Notes

- **Theorem 3 unstated $\epsilon \le 1$ regime**: The proof of
  Theorem 3 explicitly assumes $\epsilon < 1$ (`arxiv.tex:1350`) to bound $\sqrt{\epsilon} \le 1$
  when dividing by $\frac{\eta \eta_l T K}{16 \sqrt{\epsilon}}$ (`arxiv.tex:1364`), but
  $\epsilon \le 1$ is omitted from the theorem statement (`arxiv.tex:409`). Without bounding
  $\epsilon$, the displayed bound fails as $\epsilon \to \infty$
  (`exists_fedEfAms_large_eps_counterexample` in `AmsWitnesses.lean`). Both the unrestricted bound
  (`fedEfAms_convergence`) and the $\epsilon \le 1$ display (`fedEfAms_convergence_eps_le_one`)
  are formalized.
- **Corollary 1 Part 2 (`\label{coro:rates}`, `arxiv.tex:418-427`) omitted $\epsilon$-scaling and
  large-$T$ threshold**: First, `arxiv.tex:419` sets $\eta_l = \Theta(\frac{1}{K\sqrt{T}})$
  without a $\sqrt{\epsilon}$ factor and without $\epsilon \le 1$: for large $\epsilon$, every
  Theorem 3 condition holds at $\eta_l = \frac{1}{8 K L \sqrt{T} M_{\mathrm{ams}}}$, yet the
  three-term display of `arxiv.tex:425` fails (`exists_fedEfAms_coro_large_eps_counterexample`);
  for small $\epsilon$, preserving Theorem 3's step-size condition requires
  $\eta_l = \frac{\sqrt{\epsilon}}{8 K L \sqrt{T} M_{\mathrm{ams}}}$ together with the bounded-grad
  threshold $T \ge \Omega((G/L)^2)$ (`hT_grad`). Second, `arxiv.tex:425` drops Theorem 3's
  $O(G^2 d / (T \sqrt{\epsilon}))$ term, which holds non-asymptotically only by retaining
  $\frac{(C_1 + 2) G^2 d}{T \sqrt{\epsilon}}$ (`fedEfAms_coro_rate`) or under the large-$T$
  absorption threshold $\sqrt{K n}\,(C_1 + 2) G^2 d \le \sigma^2 \sqrt{\epsilon T}$
  (`fedEfAms_coro_rate_large_T`).
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

/-! ### Theorem 3 and Corollary 1 Part 2 -/

section Theorem3FedEfAms

private lemma comb_sq_helper {A c1 c2 C₁ : ℝ} (hA : 0 ≤ A) (hsq : c1 ^ 2 + c2 ^ 2 ≤ C₁ ^ 2) :
    c1 ^ 2 * (4 * A) + 4 * c2 ^ 2 * A ≤ 4 * A * C₁ ^ 2 := by
  have h4A : 0 ≤ 4 * A := mul_nonneg (by norm_num) hA
  calc c1 ^ 2 * (4 * A) + 4 * c2 ^ 2 * A = (4 * A) * (c1 ^ 2 + c2 ^ 2) := by ring
    _ ≤ (4 * A) * C₁ ^ 2 := mul_le_mul_of_nonneg_left hsq h4A
    _ = 4 * A * C₁ ^ 2 := by ring

private lemma fedEfAms_mom_err_comb
    {T K n : ℕ} (hn_pos : (0 : ℝ) < n)
    {L η_l β₁ q σ σ_g : ℝ}
    (hL : 0 ≤ L) (hη_l_nn : 0 ≤ η_l)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep1 : 8 * (K : ℝ) * L * η_l ≤ 1)
    {gSum mSum eSum : ℝ} (hgSum_nn : 0 ≤ gSum)
    (hm_bd : mSum ≤
      (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) * gSum +
      4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ) * σ ^ 2 +
      20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2))
    (he_bd : eSum ≤
      8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) ^ 2 * gSum +
      16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ)) * σ ^ 2 +
      80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2 *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) :
    let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
    (β₁ / (1 - β₁)) ^ 2 * mSum + eSum ≤
      (4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2) * gSum +
        (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) * C₁ ^ 2 / (n : ℝ)) * σ ^ 2 +
        (20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * C₁ ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
  intro C₁
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hT_nn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h64 : 64 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 ≤ 1 := by
    calc 64 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2
        = (8 * (K : ℝ) * L * η_l) ^ 2 := by ring
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hstep1 2
      _ = 1 := one_pow 2
  have h120 : 2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2 ≤
      4 * η_l ^ 2 * (K : ℝ) ^ 2 := by
    have h : 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2 ≤ 2 * η_l ^ 2 * (K : ℝ) ^ 2 := by
      calc 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2
          = (15 / 8 : ℝ) * (64 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2) * (η_l ^ 2 * (K : ℝ) ^ 2) := by
              ring
        _ ≤ (15 / 8 : ℝ) * 1 * (η_l ^ 2 * (K : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h64 (by norm_num)) (by positivity)
        _ ≤ 2 * (η_l ^ 2 * (K : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 2 * η_l ^ 2 * (K : ℝ) ^ 2 := by ring
    nlinarith only [h]
  have h60 : 60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1 ≤ 2 := by nlinarith only [h64]
  have hC1_sq : (β₁ / (1 - β₁)) ^ 2 + (2 * q / (1 - q ^ 2)) ^ 2 ≤ C₁ ^ 2 := by
    have ha : 0 ≤ β₁ / (1 - β₁) := div_nonneg hβ₁0 h1β.le
    have hb : 0 ≤ 2 * q / (1 - q ^ 2) := div_nonneg (by positivity) h1q2.le
    have hid : C₁ ^ 2 = (β₁ / (1 - β₁)) ^ 2 + (2 * q / (1 - q ^ 2)) ^ 2 +
        2 * ((β₁ / (1 - β₁)) * (2 * q / (1 - q ^ 2))) := by
      dsimp only [C₁]; ring
    rw [hid]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (mul_nonneg ha hb))
  have hm1 : mSum ≤ (4 * η_l ^ 2 * (K : ℝ) ^ 2) * gSum +
      (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
      20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) :=
    hm_bd.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h120 hgSum_nn) le_rfl) le_rfl)
  have he1 : eSum ≤ (16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 / (1 - q ^ 2) ^ 2) * gSum +
      (16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
      (80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    refine he_bd.trans ?_
    have hnum : 8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) ≤
        16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 := by
      calc 8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1)
          ≤ 8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left h60 (by positivity)
        _ = 16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 := by ring
    have hdiv_num := div_le_div_of_nonneg_right hnum (sq_nonneg (1 - q ^ 2))
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hdiv_num hgSum_nn) le_rfl) le_rfl
  have hq_sq_eq : 16 * q ^ 2 / (1 - q ^ 2) ^ 2 = 4 * (2 * q / (1 - q ^ 2)) ^ 2 := by
    field_simp [h1q2.ne']; ring
  have hc_g : (β₁ / (1 - β₁)) ^ 2 * (4 * η_l ^ 2 * (K : ℝ) ^ 2) +
      16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 / (1 - q ^ 2) ^ 2 ≤
      4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2 := by
    have hrew : (β₁ / (1 - β₁)) ^ 2 * (4 * η_l ^ 2 * (K : ℝ) ^ 2) +
        16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 / (1 - q ^ 2) ^ 2 =
        (β₁ / (1 - β₁)) ^ 2 * (4 * (η_l ^ 2 * (K : ℝ) ^ 2)) +
        4 * (2 * q / (1 - q ^ 2)) ^ 2 * (η_l ^ 2 * (K : ℝ) ^ 2) := by
      rw [show 16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 / (1 - q ^ 2) ^ 2 =
          (16 * q ^ 2 / (1 - q ^ 2) ^ 2) * (η_l ^ 2 * (K : ℝ) ^ 2) from by ring, hq_sq_eq]
      ring
    rw [hrew]
    exact (comb_sq_helper (by positivity) hC1_sq).trans_eq (by ring)
  have hc_sig : (β₁ / (1 - β₁)) ^ 2 * (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) +
      16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ)) ≤
      4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) * C₁ ^ 2 / (n : ℝ) := by
    have hsplit : 16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ)) =
        (16 * q ^ 2 / (1 - q ^ 2) ^ 2) * ((T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) := by
      rw [div_mul_div_comm]; ring
    have hrew : (β₁ / (1 - β₁)) ^ 2 * (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) +
        16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ)) =
        (β₁ / (1 - β₁)) ^ 2 * (4 * ((T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ))) +
        4 * (2 * q / (1 - q ^ 2)) ^ 2 * ((T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) := by
      rw [hsplit, hq_sq_eq]; ring
    rw [hrew]
    exact (comb_sq_helper (by positivity) hC1_sq).trans_eq (by ring)
  have hc_het : (β₁ / (1 - β₁)) ^ 2 * (20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2) +
      80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2 ≤
      20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * C₁ ^ 2 := by
    have hrew : (β₁ / (1 - β₁)) ^ 2 * (20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2) +
        80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2 =
        5 * ((β₁ / (1 - β₁)) ^ 2 * (4 * ((T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2)) +
        4 * (2 * q / (1 - q ^ 2)) ^ 2 * ((T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2)) := by
      rw [show 80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2 =
          5 * ((16 * q ^ 2 / (1 - q ^ 2) ^ 2) * ((T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2))
          from by ring, hq_sq_eq]
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (comb_sq_helper (by positivity) hC1_sq)
      (by norm_num)).trans_eq (by ring)
  have hcomb1 := add_le_add (mul_le_mul_of_nonneg_left hm1 (sq_nonneg (β₁ / (1 - β₁)))) he1
  have hcomb2 : (β₁ / (1 - β₁)) ^ 2 * ((4 * η_l ^ 2 * (K : ℝ) ^ 2) * gSum +
      (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
      20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) +
      ((16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 / (1 - q ^ 2) ^ 2) * gSum +
        (16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) ≤
      (4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2) * gSum +
        (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) * C₁ ^ 2 / (n : ℝ)) * σ ^ 2 +
        (20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * C₁ ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    have hid : (β₁ / (1 - β₁)) ^ 2 * ((4 * η_l ^ 2 * (K : ℝ) ^ 2) * gSum +
        (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
        20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) +
        ((16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 / (1 - q ^ 2) ^ 2) * gSum +
          (16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
          (80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) =
        ((β₁ / (1 - β₁)) ^ 2 * (4 * η_l ^ 2 * (K : ℝ) ^ 2) +
          16 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 / (1 - q ^ 2) ^ 2) * gSum +
        ((β₁ / (1 - β₁)) ^ 2 * (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) +
          16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        ((β₁ / (1 - β₁)) ^ 2 * (20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2) +
          80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by ring
    rw [hid]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hc_g hgSum_nn)
      (mul_le_mul_of_nonneg_right hc_sig (sq_nonneg σ)))
      (mul_le_mul_of_nonneg_right hc_het (by positivity))
  exact hcomb1.trans hcomb2

private lemma fedEfAms_g_coeff_le
    {K : ℕ} {L η η_l ε C₁ gSum : ℝ}
    (hL : 0 ≤ L) (hη_pos : 0 < η) (hη_l_pos : 0 < η_l) (hε : 0 < ε) (hgSum_nn : 0 ≤ gSum)
    (hstep1 : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hstep3 : 8 * (K : ℝ) * L * max 16 (32 * C₁ ^ 2) * η * η_l ≤ Real.sqrt ε) :
    -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * gSum +
      (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) * gSum +
      (η ^ 2 * L / ε) * ((4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2) * gSum) ≤
      -(η * η_l * (K : ℝ) / (16 * Real.sqrt ε)) * gSum := by
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h64 : 64 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 ≤ 1 := by
    calc 64 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2
        = (8 * (K : ℝ) * L * η_l) ^ 2 := by ring
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hstep1 2
      _ = 1 := one_pow 2
  have h180 : 3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2 ≤
      6 * η_l ^ 2 * (K : ℝ) ^ 2 := by
    have h : 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2 ≤ 3 * η_l ^ 2 * (K : ℝ) ^ 2 := by
      calc 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2
          = (45 / 16 : ℝ) * (64 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2) * (η_l ^ 2 * (K : ℝ) ^ 2) := by
              ring
        _ ≤ (45 / 16 : ℝ) * 1 * (η_l ^ 2 * (K : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h64 (by norm_num)) (by positivity)
        _ ≤ 3 * (η_l ^ 2 * (K : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 3 * η_l ^ 2 * (K : ℝ) ^ 2 := by ring
    nlinarith only [h]
  have h128 : 128 * η * η_l * (K : ℝ) * L ≤ Real.sqrt ε := by
    calc 128 * η * η_l * (K : ℝ) * L
        = (8 * (K : ℝ) * L) * 16 * (η * η_l) := by ring
      _ ≤ (8 * (K : ℝ) * L) * max 16 (32 * C₁ ^ 2) * (η * η_l) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
      _ = 8 * (K : ℝ) * L * max 16 (32 * C₁ ^ 2) * η * η_l := by ring
      _ ≤ Real.sqrt ε := hstep3
  have h256 : 256 * C₁ ^ 2 * η * η_l * (K : ℝ) * L ≤ Real.sqrt ε := by
    calc 256 * C₁ ^ 2 * η * η_l * (K : ℝ) * L
        = (8 * (K : ℝ) * L) * (32 * C₁ ^ 2) * (η * η_l) := by ring
      _ ≤ (8 * (K : ℝ) * L) * max 16 (32 * C₁ ^ 2) * (η * η_l) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
      _ = 8 * (K : ℝ) * L * max 16 (32 * C₁ ^ 2) * η * η_l := by ring
      _ ≤ Real.sqrt ε := hstep3
  have ht1 : (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
      gSum ≤ (3 / 64 : ℝ) * (η * η_l * (K : ℝ) / Real.sqrt ε) * gSum := by
    have h1 : η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε ≤
        6 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L / ε := by
      refine div_le_div_of_nonneg_right ?_ hε.le
      calc η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2)
          ≤ η ^ 2 * L * (6 * η_l ^ 2 * (K : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h180 (by positivity)
        _ = 6 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L := by ring
    have h2 : 6 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L / ε ≤
        (3 * η * η_l * (K : ℝ)) / (64 * Real.sqrt ε) := by
      rw [div_le_div_iff₀ hε (mul_pos (by norm_num) hrt_pos)]
      have hid1 : (6 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L) * (64 * Real.sqrt ε) =
          (3 * η * η_l * (K : ℝ) * Real.sqrt ε) * (128 * η * η_l * (K : ℝ) * L) := by ring
      have hid2 : (3 * η * η_l * (K : ℝ)) * ε =
          (3 * η * η_l * (K : ℝ) * Real.sqrt ε) * Real.sqrt ε := by
        rw [mul_assoc _ (Real.sqrt ε), Real.mul_self_sqrt hε.le]
      rw [hid1, hid2]
      exact mul_le_mul_of_nonneg_left h128 (by positivity)
    calc (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) * gSum
        ≤ (6 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L / ε) * gSum :=
          mul_le_mul_of_nonneg_right h1 hgSum_nn
      _ ≤ ((3 * η * η_l * (K : ℝ)) / (64 * Real.sqrt ε)) * gSum :=
          mul_le_mul_of_nonneg_right h2 hgSum_nn
      _ = (3 / 64 : ℝ) * (η * η_l * (K : ℝ) / Real.sqrt ε) * gSum := by ring
  have ht2 : (η ^ 2 * L / ε) * ((4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2) * gSum) ≤
      (1 / 64 : ℝ) * (η * η_l * (K : ℝ) / Real.sqrt ε) * gSum := by
    have h2 : 4 * C₁ ^ 2 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L / ε ≤
        (η * η_l * (K : ℝ)) / (64 * Real.sqrt ε) := by
      rw [div_le_div_iff₀ hε (mul_pos (by norm_num) hrt_pos)]
      have hid1 : (4 * C₁ ^ 2 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L) * (64 * Real.sqrt ε) =
          (η * η_l * (K : ℝ) * Real.sqrt ε) * (256 * C₁ ^ 2 * η * η_l * (K : ℝ) * L) := by ring
      have hid2 : (η * η_l * (K : ℝ)) * ε =
          (η * η_l * (K : ℝ) * Real.sqrt ε) * Real.sqrt ε := by
        rw [mul_assoc _ (Real.sqrt ε), Real.mul_self_sqrt hε.le]
      rw [hid1, hid2]
      exact mul_le_mul_of_nonneg_left h256 (by positivity)
    calc (η ^ 2 * L / ε) * ((4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2) * gSum)
        = (4 * C₁ ^ 2 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L / ε) * gSum := by ring
      _ ≤ ((η * η_l * (K : ℝ)) / (64 * Real.sqrt ε)) * gSum :=
          mul_le_mul_of_nonneg_right h2 hgSum_nn
      _ = (1 / 64 : ℝ) * (η * η_l * (K : ℝ) / Real.sqrt ε) * gSum := by ring
  calc -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * gSum +
        (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
          gSum +
        (η ^ 2 * L / ε) * ((4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2) * gSum)
      ≤ -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * gSum +
          (3 / 64 : ℝ) * (η * η_l * (K : ℝ) / Real.sqrt ε) * gSum +
          (1 / 64 : ℝ) * (η * η_l * (K : ℝ) / Real.sqrt ε) * gSum :=
        add_le_add (add_le_add le_rfl ht1) ht2
    _ = -(η * η_l * (K : ℝ) / (16 * Real.sqrt ε)) * gSum := by ring

private lemma fedEfAms_scale_bound
    {T K n d : ℕ} (hT_pos : (0 : ℝ) < T) (hK_pos : (0 : ℝ) < K) (hn_pos : (0 : ℝ) < n)
    {L η η_l ε σ σ_g G C₁ fGap gSum : ℝ}
    (hL : 0 ≤ L) (hη_pos : 0 < η) (hη_l_pos : 0 < η_l) (hε : 0 < ε) (hC1_nn : 0 ≤ C₁)
    (hfGap_nn : 0 ≤ fGap)
    (hstep3 : 8 * (K : ℝ) * L * max 16 (32 * C₁ ^ 2) * η * η_l ≤ Real.sqrt ε)
    (hmain_sum : (η * η_l * (K : ℝ) / (16 * Real.sqrt ε)) * gSum ≤
      fGap +
        (5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε) +
          (T : ℝ) * η ^ 2 * η_l ^ 4 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 3 * L ^ 3 / ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        ((T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * ε)) * σ ^ 2 +
        (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
          η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
          ((d : ℝ) / Real.sqrt ε) +
        (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ((d : ℝ) / ε)) :
    (T : ℝ)⁻¹ * gSum ≤
      17 * ((Real.sqrt ε * fGap) / (η * η_l * (T : ℝ) * (K : ℝ)) +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2 +
        ((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) +
        (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) := by
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hscale : (0 : ℝ) < (16 * Real.sqrt ε) / (η * η_l * (T : ℝ) * (K : ℝ)) := by positivity
  have hdiv := mul_le_mul_of_nonneg_left hmain_sum hscale.le
  have hlhs_eq : ((16 * Real.sqrt ε) / (η * η_l * (T : ℝ) * (K : ℝ))) *
      ((η * η_l * (K : ℝ) / (16 * Real.sqrt ε)) * gSum) = (T : ℝ)⁻¹ * gSum := by
    field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne', hrt_pos.ne']
  have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  let S := (16 * Real.sqrt ε) / (η * η_l * (T : ℝ) * (K : ℝ))
  have he1 : S * fGap = 16 * ((Real.sqrt ε * fGap) / (η * η_l * (T : ℝ) * (K : ℝ))) := by ring
  have he2 : S * ((5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε) +
      (T : ℝ) * η ^ 2 * η_l ^ 4 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 3 * L ^ 3 / ε) *
      (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) =
      16 * (((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
        η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
    dsimp only [S]
    field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne', hrt_pos.ne', hε.ne']
    linear_combination L ^ 2 * η * η_l * (K : ℝ) * L * 2 * (30 + 20 * C₁ ^ 2) *
      (σ ^ 2 + (K : ℝ) * 6 * σ_g ^ 2) * hsqε
  have he3 : S * (((T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * ε)) *
      σ ^ 2) = 16 * ((η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2) := by
    dsimp only [S]
    field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne', hn_pos.ne', hrt_pos.ne', hε.ne']
    rw [hsqε]; ring
  have he4 : S * ((η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
      η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
      ((d : ℝ) / Real.sqrt ε)) =
      16 * ((((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) +
        (η * η_l * C₁ * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) +
        (η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) := by
    dsimp only [S]
    field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne', hrt_pos.ne']
    ring
  have he5 : S * ((η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ((d : ℝ) / ε)) =
      16 * ((η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) := by
    dsimp only [S]
    field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne', hrt_pos.ne', hε.ne']
    rw [hsqε]; ring
  have hrhs_eq : S * (fGap +
      (5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε) +
        (T : ℝ) * η ^ 2 * η_l ^ 4 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 3 * L ^ 3 / ε) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
      ((T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * ε)) * σ ^ 2 +
      (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
        η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
        ((d : ℝ) / Real.sqrt ε) +
      (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ((d : ℝ) / ε)) =
      16 * ((Real.sqrt ε * fGap) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2 +
        (((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) +
          (η * η_l * C₁ * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) +
        (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) := by
    rw [mul_add, mul_add, mul_add, mul_add, he1, he2, he3, he4, he5]
    ring
  have h128 : 128 * η * η_l * (K : ℝ) * L ≤ Real.sqrt ε := by
    calc 128 * η * η_l * (K : ℝ) * L
        = (8 * (K : ℝ) * L) * 16 * (η * η_l) := by ring
      _ ≤ (8 * (K : ℝ) * L) * max 16 (32 * C₁ ^ 2) * (η * η_l) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
      _ = 8 * (K : ℝ) * L * max 16 (32 * C₁ ^ 2) * η * η_l := by ring
      _ ≤ Real.sqrt ε := hstep3
  have hC1_absorb : (η * η_l * C₁ * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) ≤
      (1 / 128 : ℝ) * (((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ)) := by
    have hC1_le : C₁ ≤ C₁ + 1 := le_add_of_nonneg_right zero_le_one
    have hstep_div : η * η_l * L * (K : ℝ) / Real.sqrt ε ≤ 1 / 128 := by
      rw [div_le_div_iff₀ hrt_pos (by norm_num)]
      nlinarith only [h128]
    have hfac : (η * η_l * C₁ * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) =
        (η * η_l * L * (K : ℝ) / Real.sqrt ε) *
          (C₁ * G ^ 2 * (d : ℝ) / (T : ℝ)) := by
      field_simp [hT_pos.ne', hrt_pos.ne']
    calc (η * η_l * C₁ * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)
        = (η * η_l * L * (K : ℝ) / Real.sqrt ε) *
            (C₁ * G ^ 2 * (d : ℝ) / (T : ℝ)) := hfac
      _ ≤ (1 / 128 : ℝ) * ((C₁ + 1) * G ^ 2 * (d : ℝ) / (T : ℝ)) :=
          mul_le_mul hstep_div (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC1_le (sq_nonneg G)) (Nat.cast_nonneg d))
            hT_pos.le) (by positivity) (by norm_num)
      _ = (1 / 128 : ℝ) * (((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ)) := by ring
  change S * _ ≤ _ at hdiv
  rw [hlhs_eq, hrhs_eq] at hdiv
  let tA := (Real.sqrt ε * fGap) / (η * η_l * (T : ℝ) * (K : ℝ))
  let tB := ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
      η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε) *
    (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)
  let tC := (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2
  let tD := ((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ)
  let tD_rem := (η * η_l * C₁ * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)
  let tE := (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)
  have htA_nn : 0 ≤ tA := by positivity
  have htB_nn : 0 ≤ tB := by positivity
  have htC_nn : 0 ≤ tC := by positivity
  have htD_nn : 0 ≤ tD :=
    div_nonneg (mul_nonneg (mul_nonneg (add_nonneg hC1_nn zero_le_one) (sq_nonneg G))
      (Nat.cast_nonneg d)) hT_pos.le
  have htE_nn : 0 ≤ tE := by positivity
  have h16_17 : ∀ a b c e f' : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e → 0 ≤ f' →
      16 * (a + b + c + (e + (1 / 128 : ℝ) * e) + f') ≤
        17 * (a + b + c + e + f') := fun a b c e f' ha hb hc he hf' ↦ by
    nlinarith only [ha, hb, hc, he, hf']
  have hterm_le : tA + tB + tC + (tD + tD_rem) + tE ≤
      tA + tB + tC + (tD + (1 / 128 : ℝ) * tD) + tE :=
    add_le_add (add_le_add le_rfl (add_le_add le_rfl hC1_absorb)) le_rfl
  exact hdiv.trans
    ((mul_le_mul_of_nonneg_left hterm_le (by norm_num)).trans
      (h16_17 tA tB tC tD tE htA_nn htB_nn htC_nn htD_nn htE_nn))

private lemma fedEfAms_convergence_alg
    {T K n d : ℕ} (hT_pos : (0 : ℝ) < T) (hK_pos : (0 : ℝ) < K) (hn_pos : (0 : ℝ) < n)
    {L η η_l β₁ q ε σ σ_g G : ℝ}
    (hL : 0 ≤ L)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε)
    (hstep1 : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hstep3 : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      8 * (K : ℝ) * L * max 16 (32 * C₁ ^ 2) * η * η_l ≤ Real.sqrt ε)
    {fDiff fGap gSum mSum eSum d1Sum d2Sum : ℝ}
    (hf_le : -fDiff ≤ fGap) (hfGap_nn : 0 ≤ fGap) (hgSum_nn : 0 ≤ gSum)
    (hd1_sum : d1Sum ≤ (d : ℝ) / Real.sqrt ε) (hd2_sum : d2Sum ≤ (d : ℝ) / ε)
    (hm_bd : mSum ≤
      (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) * gSum +
      4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ) * σ ^ 2 +
      20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2))
    (he_bd : eSum ≤
      8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) ^ 2 * gSum +
      16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ)) * σ ^ 2 +
      80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2 *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2))
    (hsum_round : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      fDiff ≤ -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * gSum +
        (5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
          gSum +
        (6 * (T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L / ((n : ℝ) * ε)) * σ ^ 2 +
        (30 * (T : ℝ) * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η ^ 2 * L / ε) * ((β₁ / (1 - β₁)) ^ 2 * mSum + eSum) +
        (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
          η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) * d1Sum +
        (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * d2Sum) :
    let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
    (T : ℝ)⁻¹ * gSum ≤
      17 * ((Real.sqrt ε * fGap) / (η * η_l * (T : ℝ) * (K : ℝ)) +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2 +
        ((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) +
        (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) := by
  intro C₁
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hC1_nn : 0 ≤ C₁ :=
    add_nonneg (div_nonneg hβ₁0 h1β.le) (div_nonneg (mul_nonneg zero_le_two hq0) h1q2.le)
  have hmom_comb := fedEfAms_mom_err_comb hn_pos hL hη_l_pos.le hβ₁0 hβ₁1 hq0 hq1
    hstep1 hgSum_nn hm_bd he_bd
  have hg_coeff := fedEfAms_g_coeff_le hL hη_pos hη_l_pos hε hgSum_nn hstep1 hstep3
  have hd1_coeff_nn : 0 ≤ η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
      η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη_pos.le hη_l_pos.le)
        (add_nonneg hC1_nn zero_le_one)) hK_pos.le) (sq_nonneg G))
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (sq_nonneg η) (sq_nonneg η_l)) (add_nonneg (sq_nonneg C₁) hC1_nn)) hL)
        (sq_nonneg (K : ℝ))) (sq_nonneg G)) hrt_pos.le)
  have hmom_mul := mul_le_mul_of_nonneg_left hmom_comb (by positivity : 0 ≤ η ^ 2 * L / ε)
  have hd1_mul := mul_le_mul_of_nonneg_left hd1_sum hd1_coeff_nn
  have hd2_mul := mul_le_mul_of_nonneg_left hd2_sum
    (by positivity : 0 ≤ η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2)
  have hround_ub : fDiff ≤
      -(η * η_l * (K : ℝ) / (16 * Real.sqrt ε)) * gSum +
      ((5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε) +
        (T : ℝ) * η ^ 2 * η_l ^ 4 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 3 * L ^ 3 / ε) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
      ((T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * ε)) * σ ^ 2 +
      (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
        η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
        ((d : ℝ) / Real.sqrt ε) +
      (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ((d : ℝ) / ε)) := by
    have hstepA := add_le_add (add_le_add (add_le_add
      (le_rfl : (-(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * gSum +
        (5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
          gSum +
        (6 * (T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L / ((n : ℝ) * ε)) * σ ^ 2 +
        (30 * (T : ℝ) * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) ≤ _)
      hmom_mul) hd1_mul) hd2_mul
    have h1 := hsum_round.trans hstepA
    calc fDiff
        ≤ (-(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * gSum +
            (5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
              (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
            (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
              gSum +
            (6 * (T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L / ((n : ℝ) * ε)) * σ ^ 2 +
            (30 * (T : ℝ) * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / ε) *
              (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) +
            (η ^ 2 * L / ε) * ((4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2) * gSum +
              (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) * C₁ ^ 2 / (n : ℝ)) * σ ^ 2 +
              (20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * C₁ ^ 2) *
                (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) +
            (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
              η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
              ((d : ℝ) / Real.sqrt ε) +
            (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ((d : ℝ) / ε) := h1
      _ = (-(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * gSum +
            (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
              gSum +
            (η ^ 2 * L / ε) * ((4 * η_l ^ 2 * (K : ℝ) ^ 2 * C₁ ^ 2) * gSum)) +
          ((5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε) +
            (T : ℝ) * η ^ 2 * η_l ^ 4 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 3 * L ^ 3 / ε) *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          ((T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * ε)) * σ ^ 2 +
          (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
            η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
            ((d : ℝ) / Real.sqrt ε) +
          (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ((d : ℝ) / ε)) := by ring
      _ ≤ _ := add_le_add hg_coeff le_rfl
  have hmain_sum : (η * η_l * (K : ℝ) / (16 * Real.sqrt ε)) * gSum ≤
      fGap +
        (5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε) +
          (T : ℝ) * η ^ 2 * η_l ^ 4 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 3 * L ^ 3 / ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        ((T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * ε)) * σ ^ 2 +
        (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
          η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
          ((d : ℝ) / Real.sqrt ε) +
        (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ((d : ℝ) / ε) := by
    have hadd := add_le_add hf_le hround_ub
    calc (η * η_l * (K : ℝ) / (16 * Real.sqrt ε)) * gSum
        = (-fDiff + fDiff) + (η * η_l * (K : ℝ) / (16 * Real.sqrt ε)) * gSum := by ring
      _ ≤ _ := add_le_add hadd le_rfl
      _ = _ := by ring
  exact fedEfAms_scale_bound hT_pos hK_pos hn_pos hL hη_pos hη_l_pos hε hC1_nn hfGap_nn
    hstep3 hmain_sum

private lemma fedEfAms_objGap_nonneg {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) {η η_l β₁ β₂ ε σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    0 ≤ ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar := by
  obtain ⟨h0_sm, h0_lp⟩ := hvar.2.2.1 0 hT
  have h0_eq : (fun ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε 0 ω).theta) = θ₀ := rfl
  have h0_int : Integrable (fun ω ↦ clientAvgObj f (θ₀ ω)) P :=
    integrable_clientAvgObj_of_memLp hsmooth
      (h0_eq ▸ (h0_sm.mono (ℱ.le _)).aestronglyMeasurable (μ := P))
      (h0_eq ▸ h0_lp)
  have hconst : (∫ _ : Ω, clientAvgObj f θStar ∂P) = clientAvgObj f θStar := by simp
  have hle : clientAvgObj f θStar ≤ ∫ ω, clientAvgObj f (θ₀ ω) ∂P := by
    rw [← hconst]
    exact integral_mono (integrable_const _) h0_int fun ω ↦ hmin (Set.mem_univ _)
  linarith only [hle]

/-- **Theorem 3**: Convergence rate of Fed-EF-AMS on smooth non-convex
objectives under bounded stochastic gradient variance, bounded client heterogeneity, and bounded
stochastic gradient norms. -/
theorem fedEfAms_convergence {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) {η η_l β₁ β₂ ε σ σ_g G : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hgrad : HasBoundedGradients g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l G)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦
        localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).err i) T q_A)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    (hstep1 : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hstep2 : 4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * (K : ℝ) * G * η_l ≤ (1 - q ^ 2) * Real.sqrt ε)
    (hstep3 : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      8 * (K : ℝ) * L * max 16 (32 * C₁ ^ 2) * η * η_l ≤ Real.sqrt ε)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta)‖ ^ 2 ∂P ≤
      17 * ((Real.sqrt ε * (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2 +
        ((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) +
        (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) := by
  intro C₁
  have hL : 0 ≤ L := hsmooth.1
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let st := fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε
  let θSeq := fun s ω ↦ (st s ω).theta
  let x := fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε
  let m' := uncompressedMom θSeq g K η_l β₁
  let E := errorMom (fun r ω' ↦ (st r ω').err) β₁
  let D := fun ω s ↦ invSqrtDiff (fun r ↦ st r ω) ε s
  let gSum0 : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P
  let mSum0 : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖m' t ω‖ ^ 2 ∂P
  let eSum0 : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖E t ω‖ ^ 2 ∂P
  let d1Sum0 : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P
  let d2Sum0 : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖D ω (t + 1)‖ ^ 2 ∂P
  have hsum_round0 : ∫ ω, clientAvgObj f (x T ω) ∂P - ∫ ω, clientAvgObj f (x 0 ω) ∂P ≤
      -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * gSum0 +
        (5 * (T : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
          gSum0 +
        (6 * (T : ℝ) * η ^ 2 * η_l ^ 2 * (K : ℝ) * L / ((n : ℝ) * ε)) * σ ^ 2 +
        (30 * (T : ℝ) * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η ^ 2 * L / ε) * ((β₁ / (1 - β₁)) ^ 2 * mSum0 + eSum0) +
        (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
          η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) * d1Sum0 +
        (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * d2Sum0 := by
    have htele : ∑ t ∈ Finset.range T,
        (∫ ω, clientAvgObj f (x (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (x t ω) ∂P) =
        ∫ ω, clientAvgObj f (x T ω) ∂P - ∫ ω, clientAvgObj f (x 0 ω) ∂P :=
      Finset.sum_range_sub (fun t ↦ ∫ ω, clientAvgObj f (x t ω) ∂P) T
    have hle := Finset.sum_le_sum fun t ht ↦ fedEfAms_round_le θ₀ hC_meas hC hsmooth g
      hT hK hn hvar hgrad hη_pos hη_l_pos hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqC hq1 hstep1 hstep2
      (Finset.mem_range.mp ht)
    rw [htele] at hle
    refine hle.trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, gSum0, mSum0, eSum0, d1Sum0, d2Sum0]
    ring
  have hmSum_le : mSum0 ≤ ∑ t ∈ Finset.range T, ∫ ω, ‖m' (t + 1) ω‖ ^ 2 ∂P := by
    have h0 : ∫ ω, ‖m' 0 ω‖ ^ 2 ∂P = 0 := by simp [m']
    have hT_nn : 0 ≤ ∫ ω, ‖m' T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : mSum0 + ∫ ω, ‖m' T ω‖ ^ 2 ∂P =
        ∫ ω, ‖m' 0 ω‖ ^ 2 ∂P + ∑ t ∈ Finset.range T, ∫ ω, ‖m' (t + 1) ω‖ ^ 2 ∂P := by
      dsimp only [mSum0]
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    linarith only [h0, hT_nn, h1]
  have heSum_le : eSum0 ≤ ∑ t ∈ Finset.range T, ∫ ω, ‖E (t + 1) ω‖ ^ 2 ∂P := by
    have h0 : ∫ ω, ‖E 0 ω‖ ^ 2 ∂P = 0 := by simp [E]
    have hT_nn : 0 ≤ ∫ ω, ‖E T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : eSum0 + ∫ ω, ‖E T ω‖ ^ 2 ∂P =
        ∫ ω, ‖E 0 ω‖ ^ 2 ∂P + ∑ t ∈ Finset.range T, ∫ ω, ‖E (t + 1) ω‖ ^ 2 ∂P := by
      dsimp only [eSum0]
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    linarith only [h0, hT_nn, h1]
  have hm_bd0 : mSum0 ≤
      (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) * gSum0 +
      4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ) * σ ^ 2 +
      20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) :=
    hmSum_le.trans (sum_uncompressedMom_norm_sq_le hsmooth hvar hη_l_pos.le hstep1 hβ₁0 hβ₁1)
  have he_bd0 : eSum0 ≤
      8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) ^ 2 * gSum0 +
      16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ)) * σ ^ 2 +
      80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2 *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) :=
    heSum_le.trans (fedEfAms_sum_errorMom_norm_sq_le θ₀ hC_meas hC hsmooth g hvar
      hη_l_pos.le hstep1 hβ₁0 hβ₁1 hdisc hqA hq1)
  have hgSum0_nn : 0 ≤ gSum0 := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨_, _, hd1_sum0, hd2_sum0⟩ :=
    invSqrtDiff_integrable_and_sums θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε
  obtain ⟨_, hx0_lp⟩ := fedEfAmsVirtual_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε 0
    (Nat.zero_le T)
  obtain ⟨_, hxT_lp⟩ := fedEfAmsVirtual_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε T le_rfl
  have hsub_min0 : ∫ ω, clientAvgObj f (x 0 ω) ∂P - ∫ ω, clientAvgObj f (x T ω) ∂P ≤
      ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar := by
    have hx0_eq : x 0 = θ₀ := funext fun ω ↦ fedEfAmsVirtual_zero θ₀ C g K η η_l β₁ β₂ ε ω
    have hmin_step : ∫ ω, clientAvgObj f (x 0 ω) ∂P - ∫ ω, clientAvgObj f (x T ω) ∂P ≤
        ∫ ω, clientAvgObj f (x 0 ω) ∂P - clientAvgObj f θStar :=
      sub_integral_le_sub_isMin hsmooth hx0_lp hxT_lp hmin
    simpa only [hx0_eq] using hmin_step
  have hfGap_nn : 0 ≤ ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar :=
    fedEfAms_objGap_nonneg θ₀ hsmooth g hT hvar hmin
  have hf_le0 : -(∫ ω, clientAvgObj f (x T ω) ∂P - ∫ ω, clientAvgObj f (x 0 ω) ∂P) ≤
      ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar := by
    simpa only [neg_sub] using hsub_min0
  exact fedEfAms_convergence_alg hT_pos hK_pos hn_pos hL hη_pos hη_l_pos
    hβ₁0 hβ₁1 hq0 hq1 hε hstep1 hstep3 hf_le0 hfGap_nn hgSum0_nn
    hd1_sum0 hd2_sum0 hm_bd0 he_bd0 hsum_round0

/-- **Corollary 1 Part 2**: Tuned step-size convergence rate of Fed-EF-AMS
with $\eta = \sqrt{K n}$ and
$\eta_l = \frac{\sqrt{\epsilon}}{8 K L \sqrt{T} \max\{16, 32 C_1^2\}}$ in the linear-speedup
regime $T \ge K n$ with $\epsilon \le 1$, establishing the $O(1 / \sqrt{T K n})$ linear speedup
in the number of clients $n$, $O(1 / (T K) + \sqrt{n} / (T^{3/2} \sqrt{K}))$ heterogeneity/drift
decay, and $O((C_1 + 2) G^2 d / (T \sqrt{\epsilon}))$ adaptive second-moment drift decay. -/
theorem fedEfAms_coro_rate {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF) (hL_pos : 0 < L)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) (hKn_T : K * n ≤ T)
    {β₁ β₂ ε σ σ_g G : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    (hT_grad : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * G ≤
        8 * (1 - q ^ 2) * L * Real.sqrt T * max 16 (32 * C₁ ^ 2))
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar)
    (hvar : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ := Real.sqrt ε / (8 * (K : ℝ) * L * Real.sqrt T * max 16 (32 * C₁ ^ 2))
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hgrad : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ := Real.sqrt ε / (8 * (K : ℝ) * L * Real.sqrt T * max 16 (32 * C₁ ^ 2))
      HasBoundedGradients g
        (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l G)
    (hdisc : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ := Real.sqrt ε / (8 * (K : ℝ) * L * Real.sqrt T * max 16 (32 * C₁ ^ 2))
      HasCompressionDiscrepancy P C
        (fun t i ω ↦
          localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).err i) T q_A) :
    let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
    let M_ams : ℝ := max 16 (32 * C₁ ^ 2)
    let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
    let η_l : ℝ := Real.sqrt ε / (8 * (K : ℝ) * L * Real.sqrt T * M_ams)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta)‖ ^ 2 ∂P ≤
      17 * ((8 * L * M_ams *
          (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
            Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) +
          (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 +
          (1 / ((T : ℝ) * (K : ℝ)) + Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          ((C₁ + 2) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) := by
  intro C₁ M_ams η η_l
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ Real.sqrt T := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hT)
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hrt_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε_le
  have hM16 : (16 : ℝ) ≤ M_ams := le_max_left _ _
  have hMC1 : 32 * C₁ ^ 2 ≤ M_ams := le_max_right _ _
  have hM_pos : 0 < M_ams := by linarith only [hM16]
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (mul_pos hK_pos hn_pos)
  have hη_l_pos : 0 < η_l := by positivity
  have hstep1 : 8 * (K : ℝ) * L * η_l ≤ 1 := by
    have heq : 8 * (K : ℝ) * L * η_l = Real.sqrt ε / (Real.sqrt T * M_ams) := by
      dsimp only [η_l]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hM_pos.ne']
    rw [heq, div_le_one (by positivity)]
    have hden : (1 : ℝ) ≤ Real.sqrt T * M_ams := by nlinarith only [hT_ge1, hM16]
    exact hrt_le1.trans hden
  have hstep2 : 4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * (K : ℝ) * G * η_l ≤ (1 - q ^ 2) * Real.sqrt ε := by
    have heq : 4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * (K : ℝ) * G * η_l =
        (4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * G / (8 * L * Real.sqrt T * M_ams)) * Real.sqrt ε := by
      dsimp only [η_l]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hM_pos.ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ hrt_pos.le
    rw [div_le_iff₀ (by positivity)]
    have htg : 4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * G ≤
        8 * (1 - q ^ 2) * L * Real.sqrt T * M_ams := hT_grad
    linarith only [htg]
  have hη_le_T : η ≤ Real.sqrt T := Real.sqrt_le_sqrt (by exact_mod_cast hKn_T)
  have hstep3 : 8 * (K : ℝ) * L * M_ams * η * η_l ≤ Real.sqrt ε := by
    have heq : 8 * (K : ℝ) * L * M_ams * η * η_l = (η / Real.sqrt T) * Real.sqrt ε := by
      dsimp only [η_l]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hM_pos.ne']
    rw [heq]
    have hdiv1 : η / Real.sqrt T ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hT_pos)).mpr hη_le_T
    simpa using mul_le_mul_of_nonneg_right hdiv1 hrt_pos.le
  have hthm := fedEfAms_convergence θ₀ hC_meas hC hsmooth g hT hK hn hvar hgrad
    hη_pos hη_l_pos hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε_pos hdisc hqC hqA hq1 hstep1 hstep2 hstep3 hmin
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hG := hgrad.1
  have hinit : (Real.sqrt ε * (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
      (η * η_l * (T : ℝ) * (K : ℝ)) =
      (8 * L * M_ams * (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
        Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
    have hsqrt_T : (T : ℝ) = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT_pos.le).symm
    have hsqrt_TKn : Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) = Real.sqrt T * η := by
      dsimp only [η]; rw [mul_assoc, Real.sqrt_mul hT_pos.le]
    dsimp only [η_l]
    rw [hsqrt_TKn]
    nth_rw 2 [hsqrt_T]
    field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hM_pos.ne',
      hη_pos.ne', hrt_pos.ne']
  have hvar_term : (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2 ≤
      (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 := by
    have hsqrt_Kn : η = Real.sqrt K * Real.sqrt n := Real.sqrt_mul hK_pos.le (n : ℝ)
    have hsqrt_TKn : Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) =
        Real.sqrt T * Real.sqrt K * Real.sqrt n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hT_pos.le]
    have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
    have hK_eq : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK_pos.le).symm
    have heq : η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε) =
        ((6 + 4 * C₁ ^ 2) / (8 * M_ams)) / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
      dsimp only [η_l]
      rw [hsqrt_TKn, hsqrt_Kn]
      nth_rw 2 [hK_eq]
      nth_rw 2 [hn_eq]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne',
        (Real.sqrt_pos.mpr hK_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne', hM_pos.ne', hrt_pos.ne']
    have hle1 : (6 + 4 * C₁ ^ 2) / (8 * M_ams) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [hM16, hMC1]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ)
    rw [heq]
    exact div_le_div_of_nonneg_right hle1 (Real.sqrt_nonneg _)
  have hdrift_term : ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
      η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε) *
      (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) ≤
      (1 / ((T : ℝ) * (K : ℝ)) + Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    have hd1 : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤ 1 / ((T : ℝ) * (K : ℝ)) := by
      have heq : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 =
          (5 * ε / (128 * M_ams ^ 2)) * (1 / ((T : ℝ) * (K : ℝ))) := by
        have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
        have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
        dsimp only [η_l]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hM_pos.ne']
        rw [hsqT, hsqε]
        ring
      have hle1 : 5 * ε / (128 * M_ams ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h256_M : 256 ≤ M_ams ^ 2 := by nlinarith only [hM16]
        linarith only [hε_le, h256_M]
      rw [heq]
      simpa using mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ 1 / ((T : ℝ) * (K : ℝ)))
    have hd2 : η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε ≤
        Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K) := by
      have hT32 : (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) * Real.sqrt T := by
        have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
        rw [hsplit, Real.rpow_add hT_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      have hsqrt_Kn : η = Real.sqrt K * Real.sqrt n := Real.sqrt_mul hK_pos.le (n : ℝ)
      have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
      have heq : η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε =
          ((30 + 20 * C₁ ^ 2) * ε / (512 * M_ams ^ 3)) *
            (Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) := by
        have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
        have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
        dsimp only [η_l]
        rw [hT32, hsqrt_Kn]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne',
          (Real.sqrt_pos.mpr hK_pos).ne', hM_pos.ne', hrt_pos.ne']
        rw [hsqT, hsqε, hsqK]
        ring
      have hle1 : (30 + 20 * C₁ ^ 2) * ε / (512 * M_ams ^ 3) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h30 : 30 + 20 * C₁ ^ 2 ≤ 3 * M_ams := by linarith only [hM16, hMC1]
        have hM2 : 1 ≤ M_ams ^ 2 := by
          calc (1 : ℝ) ≤ 16 ^ 2 := by norm_num
            _ ≤ M_ams ^ 2 := pow_le_pow_left₀ (by norm_num) hM16 2
        have h3M : 3 * M_ams ≤ 512 * M_ams ^ 3 := by
          calc 3 * M_ams ≤ 512 * M_ams := by linarith only [hM_pos]
            _ = 512 * M_ams * 1 := (mul_one _).symm
            _ ≤ 512 * M_ams * M_ams ^ 2 :=
                mul_le_mul_of_nonneg_left hM2 (mul_nonneg (by norm_num) hM_pos.le)
            _ = 512 * M_ams ^ 3 := by ring
        calc (30 + 20 * C₁ ^ 2) * ε
            ≤ (30 + 20 * C₁ ^ 2) * 1 := mul_le_mul_of_nonneg_left hε_le (by positivity)
          _ = 30 + 20 * C₁ ^ 2 := mul_one _
          _ ≤ 3 * M_ams := h30
          _ ≤ 512 * M_ams ^ 3 := h3M
      rw [heq]
      simpa using mul_le_mul_of_nonneg_right hle1
        (by positivity : 0 ≤ Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K))
    exact mul_le_mul_of_nonneg_right (add_le_add hd1 hd2) (by positivity)
  have hd_term : ((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) +
      (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) ≤
      ((C₁ + 2) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) := by
    have hq0 : 0 ≤ q := hC.nonneg.trans hqC
    have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith only [hq0, hq1])
    have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
    have hC1_nn : 0 ≤ C₁ :=
      add_nonneg (div_nonneg hβ₁0 h1β.le)
        (div_nonneg (mul_nonneg zero_le_two hq0) h1q2.le)
    have hη_ηl_C1 : η * η_l * C₁ ^ 2 * L * (K : ℝ) ≤ Real.sqrt ε / 256 := by
      have heq : η * η_l * C₁ ^ 2 * L * (K : ℝ) =
          (η / Real.sqrt T) * (C₁ ^ 2 / M_ams) * (Real.sqrt ε / 8) := by
        dsimp only [η_l]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hM_pos.ne']
      rw [heq]
      have h1 : η / Real.sqrt T ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hT_pos)).mpr hη_le_T
      have h2 : C₁ ^ 2 / M_ams ≤ 1 / 32 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        linarith only [hMC1]
      calc (η / Real.sqrt T) * (C₁ ^ 2 / M_ams) * (Real.sqrt ε / 8)
          ≤ (1 * (1 / 32 : ℝ)) * (Real.sqrt ε / 8) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (div_nonneg (sq_nonneg _) hM_pos.le) zero_le_one) (by positivity)
        _ = Real.sqrt ε / 256 := by ring
    have hp1 : ((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) ≤
        ((C₁ + 1) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) := by
      have hnum_nn : 0 ≤ (C₁ + 1) * G ^ 2 * (d : ℝ) :=
        mul_nonneg (mul_nonneg (add_nonneg hC1_nn zero_le_one) (sq_nonneg G)) (Nat.cast_nonneg d)
      exact div_le_div_of_nonneg_left hnum_nn (mul_pos hT_pos hrt_pos)
        (by simpa using mul_le_mul_of_nonneg_left hrt_le1 hT_pos.le)
    have hp2 : (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) ≤
        (G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) := by
      have hdiv2 : 2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) ≤ 1 := by linarith only [hη_ηl_C1, hrt_le1]
      calc (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)
          = (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ)) *
              ((G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) := by ring
        _ ≤ 1 * ((G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) :=
            mul_le_mul_of_nonneg_right hdiv2 (by positivity)
        _ = (G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) := one_mul _
    calc ((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) +
          (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)
        ≤ ((C₁ + 1) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) +
            (G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) := add_le_add hp1 hp2
      _ = ((C₁ + 2) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) := by ring
  refine hthm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let I₀ := (8 * L * M_ams * (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
      Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))
  have hinit' : (Real.sqrt ε * (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
      (η * η_l * (T : ℝ) * (K : ℝ)) = I₀ := hinit
  rw [hinit']
  have hcomb_coro : I₀ +
      ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
        η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
      (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2 +
      (((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) +
        (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε)) ≤
      I₀ +
      (1 / ((T : ℝ) * (K : ℝ)) + Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
      (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 +
      ((C₁ + 2) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) :=
    add_le_add (add_le_add (add_le_add le_rfl hdrift_term) hvar_term) hd_term
  exact (le_of_eq (by abel)).trans (hcomb_coro.trans_eq (by abel))

/-- **Corollary 1 Part 2 large-$T$ regime (`\label{coro:rates}`, `arxiv.tex:425`)**: Under the
hypotheses of `fedEfAms_coro_rate` together with the large-$T$ threshold
$\sqrt{K n}\,(C_1 + 2) G^2 d \le \sigma^2 \sqrt{\epsilon T}$ (equivalently
$T \ge \frac{K n (C_1 + 2)^2 G^4 d^2}{\sigma^4 \epsilon}$ when $\sigma > 0$), the adaptive
second-moment remainder $\frac{(C_1 + 2) G^2 d}{T \sqrt{\epsilon}}$ is dominated by
$\frac{\sigma^2}{\sqrt{T K n}}$, recovering the exact three-term bound displayed in
`arxiv.tex:425`. -/
theorem fedEfAms_coro_rate_large_T {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF) (hL_pos : 0 < L)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) (hKn_T : K * n ≤ T)
    {β₁ β₂ ε σ σ_g G : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    (hT_grad : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * G ≤
        8 * (1 - q ^ 2) * L * Real.sqrt T * max 16 (32 * C₁ ^ 2))
    (hT_sigma : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      Real.sqrt ((K : ℝ) * (n : ℝ)) * ((C₁ + 2) * G ^ 2 * (d : ℝ)) ≤
        σ ^ 2 * Real.sqrt ε * Real.sqrt T)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar)
    (hvar : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ := Real.sqrt ε / (8 * (K : ℝ) * L * Real.sqrt T * max 16 (32 * C₁ ^ 2))
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hgrad : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ := Real.sqrt ε / (8 * (K : ℝ) * L * Real.sqrt T * max 16 (32 * C₁ ^ 2))
      HasBoundedGradients g
        (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l G)
    (hdisc : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ := Real.sqrt ε / (8 * (K : ℝ) * L * Real.sqrt T * max 16 (32 * C₁ ^ 2))
      HasCompressionDiscrepancy P C
        (fun t i ω ↦
          localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).err i) T q_A) :
    let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
    let M_ams : ℝ := max 16 (32 * C₁ ^ 2)
    let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
    let η_l : ℝ := Real.sqrt ε / (8 * (K : ℝ) * L * Real.sqrt T * M_ams)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta)‖ ^ 2 ∂P ≤
      34 * ((8 * L * M_ams *
          (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
            Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) +
          (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 +
          (1 / ((T : ℝ) * (K : ℝ)) + Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  intro C₁ M_ams η η_l
  have hthm := fedEfAms_coro_rate θ₀ hC_meas hC hsmooth hL_pos g hT hK hn hKn_T
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε_pos hε_le hqC hqA hq1 hT_grad hmin hvar hgrad hdisc
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by positivity
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hrem : ((C₁ + 2) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) ≤
      (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (mul_pos hT_pos hrt_pos) hsqrt_pos]
    calc ((C₁ + 2) * G ^ 2 * (d : ℝ)) * Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))
        = Real.sqrt T * (Real.sqrt ((K : ℝ) * (n : ℝ)) * ((C₁ + 2) * G ^ 2 * (d : ℝ))) := by
          rw [mul_assoc (T : ℝ) (K : ℝ) (n : ℝ), Real.sqrt_mul hT_pos.le]; ring
      _ ≤ Real.sqrt T * (σ ^ 2 * Real.sqrt ε * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left hT_sigma (Real.sqrt_nonneg T)
      _ = σ ^ 2 * ((T : ℝ) * Real.sqrt ε) := by
          have hsqT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
          calc Real.sqrt T * (σ ^ 2 * Real.sqrt ε * Real.sqrt T)
              = σ ^ 2 * ((Real.sqrt T * Real.sqrt T) * Real.sqrt ε) := by ring
            _ = σ ^ 2 * ((T : ℝ) * Real.sqrt ε) := by rw [hsqT]
  have hgap_nn : 0 ≤ ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar :=
    fedEfAms_objGap_nonneg θ₀ hsmooth g hT hvar hmin
  have hM16 : (16 : ℝ) ≤ M_ams := le_max_left _ _
  have hinit_nn : 0 ≤ (8 * L * M_ams *
      (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
        Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
    have hL := hsmooth.1
    positivity
  have hvar_nn : 0 ≤ (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 := by positivity
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hdrift_nn : 0 ≤ (1 / ((T : ℝ) * (K : ℝ)) +
      Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by positivity
  linarith [hthm, hrem, hinit_nn, hvar_nn, hdrift_nn]

/-- **Theorem 3 under $\epsilon \le 1$ (`\label{theo:rate AMS}`, `arxiv.tex:411-412`, `1350`)**:
In the standard small-adaptivity-parameter regime $0 < \epsilon \le 1$ assumed in the proof
(`arxiv.tex:1350`), `fedEfAms_convergence` specializes directly to the five-term bound displayed
in Theorem 3. -/
theorem fedEfAms_convergence_eps_le_one {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) {η η_l β₁ β₂ ε σ σ_g G : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hgrad : HasBoundedGradients g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l G)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦
        localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).err i) T q_A)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    (hstep1 : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hstep2 : 4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * (K : ℝ) * G * η_l ≤ (1 - q ^ 2) * Real.sqrt ε)
    (hstep3 : let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
      8 * (K : ℝ) * L * max 16 (32 * C₁ ^ 2) * η * η_l ≤ Real.sqrt ε)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta)‖ ^ 2 ∂P ≤
      17 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 / Real.sqrt ε +
          η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / ε) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * ε)) * σ ^ 2 +
        ((C₁ + 1) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) +
        (3 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * ε)) := by
  intro C₁
  have hthm := fedEfAms_convergence θ₀ hC_meas hC hsmooth g hT hK hn hvar hgrad
    hη_pos hη_l_pos hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hdisc hqC hqA hq1 hstep1 hstep2 hstep3 hmin
  have hL := hsmooth.1
  have hG := hgrad.1
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith only [hq0, hq1])
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hC1_nn : 0 ≤ C₁ :=
    add_nonneg (div_nonneg hβ₁0 h1β.le) (div_nonneg (mul_nonneg zero_le_two hq0) h1q2.le)
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hrt_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε_le
  have hε_le_rt : ε ≤ Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
      _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le1 hrt_pos.le
      _ = Real.sqrt ε := one_mul _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgap_nn : 0 ≤ ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar :=
    fedEfAms_objGap_nonneg θ₀ hsmooth g hT hvar hmin
  have ht1 : (Real.sqrt ε * (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
      (η * η_l * (T : ℝ) * (K : ℝ)) ≤
      (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
        (η * η_l * (T : ℝ) * (K : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa using mul_le_mul_of_nonneg_right hrt_le1 hgap_nn
  have ht2a : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤
      (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 / Real.sqrt ε := by
    have hnn : 0 ≤ (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 := by positivity
    simpa [div_one] using div_le_div_of_nonneg_left hnn hrt_pos hrt_le1
  have ht2b : η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / Real.sqrt ε ≤
      η * η_l ^ 3 * (30 + 20 * C₁ ^ 2) * (K : ℝ) ^ 2 * L ^ 3 / ε :=
    div_le_div_of_nonneg_left (by positivity) hε hε_le_rt
  have ht2 := mul_le_mul_of_nonneg_right (add_le_add ht2a ht2b)
    (by positivity : 0 ≤ σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)
  have ht3 : (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * Real.sqrt ε)) * σ ^ 2 ≤
      (η * η_l * L * (6 + 4 * C₁ ^ 2) / ((n : ℝ) * ε)) * σ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ)
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hn_pos hε)
      (mul_le_mul_of_nonneg_left hε_le_rt hn_pos.le)
  have ht4 : ((C₁ + 1) * G ^ 2 * (d : ℝ)) / (T : ℝ) ≤
      ((C₁ + 1) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) := by
    have hnum_nn : 0 ≤ (C₁ + 1) * G ^ 2 * (d : ℝ) :=
      mul_nonneg (mul_nonneg (add_nonneg hC1_nn zero_le_one) (sq_nonneg G)) (Nat.cast_nonneg d)
    exact div_le_div_of_nonneg_left hnum_nn (mul_pos hT_pos hrt_pos)
      (by simpa using mul_le_mul_of_nonneg_left hrt_le1 hT_pos.le)
  have ht5 : (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) ≤
      (3 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * ε) := by
    have hle : (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * Real.sqrt ε) ≤
        (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * ε) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hT_pos hε)
        (mul_le_mul_of_nonneg_left hε_le_rt hT_pos.le)
    have hnn : 0 ≤ (η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * ε) := by
      positivity
    have hid2 : (2 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * ε) =
        2 * ((η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * ε)) := by ring
    have hid3 : (3 * η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * ε) =
        3 * ((η * η_l * C₁ ^ 2 * L * (K : ℝ) * G ^ 2 * (d : ℝ)) / ((T : ℝ) * ε)) := by ring
    exact hle.trans (by rw [hid2, hid3]; nlinarith only [hnn])
  refine hthm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5

end Theorem3FedEfAms

end Papers.arxiv_2211_14292

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Tanabe, Ellen H. Fukuda, Nobuo
   Yamashita, "A globally convergent fast iterative shrinkage-thresholding algorithm with a new
   momentum factor for single and multi-objective convex optimization", arXiv:2205.05262 (v1),
   https://arxiv.org/abs/2205.05262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_05262.AlgorithmDescent

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Lyapunov Key Relation and $O(1 / k^2)$ Convergence Rates

Lyapunov key inequality (`key_relation`, `key_relation_ereal`), polynomial-weighted rate
inequality (`acc_conv_rate_bound`), the $O(1 / k^2)$ convergence rate of the multi-objective
merit function `u_0(x^k)`, the classical FISTA bound `u_0(x^k) ≤ 2 ℓ R / (k+1)^2` at
`(a, b) = (0, 1 / 4)`, and the step-norm decay and summability rates for `a > 0` and `ℓ > L`.

## Main declarations

* `Papers.arxiv_2205_05262.key_relation`,
  `Papers.arxiv_2205_05262.key_relation_ereal`:
  Lyapunov key inequality (`\label{thm:key relation}`).
* `Papers.arxiv_2205_05262.acc_conv_rate_bound`: polynomial-weighted rate inequality
  (`\label{thm:acc conv rate}`).
* `Papers.arxiv_2205_05262.meritFn_accPGX_le_div_polyQ1`,
  `Papers.arxiv_2205_05262.meritFn_accPGX_zero_quarter_le`,
  `Papers.arxiv_2205_05262.meritFn_accPGX_le`,
  `Papers.arxiv_2205_05262.isBigO_meritFn_accPGX`:
  `O(1 / k^2)` merit-function convergence rate and classical FISTA rate.
* `Papers.arxiv_2205_05262.norm_sub_accPGX_sq_le`,
  `Papers.arxiv_2205_05262.isBigO_norm_sub_accPGX_sq`,
  `Papers.arxiv_2205_05262.summable_mul_norm_sub_accPGX_sq`,
  `Papers.arxiv_2205_05262.summable_sq_mul_norm_sub_accPGY_sq`,
  `Papers.arxiv_2205_05262.summable_sq_mul_norm_sub_accPGY_sq_succ`:
  step-norm decay and summability rates when `a > 0` or `ℓ > L`.

## Source correspondence

Read against `sections/preliminaries.tex` and
`sections/generalization.tex` (`arXiv:2205.05262v1`,
compiled `jmlr2e` numbering):

* Compiled Lemma 9 (standalone `generalization.tex`: Lemma 5, `\label{thm:key relation}`),
  compiled Lemma 10 (standalone `generalization.tex`: Lemma 6, `\label{thm:acc conv rate}`):
  `key_relation`, `key_relation_ereal`, `acc_conv_rate_bound`.
* Compiled Theorem 5 (ii) (standalone `generalization.tex`: Theorem 1 (ii),
  `\label{thm:main theomrem of stepsize section:O(1/k2)}`),
  Theorem 3 (`\label{thm:conv rate}`), compiled Remark 11 (standalone `generalization.tex`:
  Remark 7):
  `meritFn_accPGX_le`, `isBigO_meritFn_accPGX`, `meritFn_accPGX_zero_quarter_le`,
  `norm_sub_accPGX_sq_le`, `isBigO_norm_sub_accPGX_sq`, `summable_mul_norm_sub_accPGX_sq`,
  `summable_sq_mul_norm_sub_accPGY_sq`, `summable_sq_mul_norm_sub_accPGY_sq_succ`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2205_05262

/-! ### Bounded level-set fiber approximation -/

section BoundedFiber

variable {E ι : Type*} [NormedAddCommGroup E]

/-- Under `HasBoundedLevelRadius f g x₀`, any `y ∈ levelSet f g (objective f g x₀)` is dominated
by some `z` with `‖z - x₀‖^2 ≤ levelRadius f g x₀ + ε`. -/
theorem exists_dominating_bounded_point
    {f : ι → E → ℝ} {g : ι → E → EReal}
    {x₀ y : E} (hy : y ∈ levelSet f g (objective f g x₀))
    (hb : HasBoundedLevelRadius f g x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : E, (∀ i, objective f g z i ≤ objective f g y i) ∧
      ‖z - x₀‖ ^ 2 ≤ levelRadius f g x₀ + ε := by
  obtain ⟨xStar, hxStar_opt, hxStar_le⟩ := hb.1 y hy
  have hxStar_lvl : xStar ∈ levelSet f g (objective f g x₀) := fun i ↦
    (hxStar_le i).trans (hy i)
  set S : Set ℝ :=
    {d : ℝ | ∃ z : E, objective f g z = objective f g xStar ∧ d = ‖z - x₀‖ ^ 2}
  have hS_ne : S.Nonempty := ⟨‖xStar - x₀‖ ^ 2, xStar, rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro d ⟨z, _, rfl⟩; exact sq_nonneg _⟩
  have hlt : sInf S < sInf S + ε := by linarith
  obtain ⟨d, ⟨z, hz_eq, rfl⟩, hd_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).1 hlt
  have hinf_le : sInf S ≤ levelRadius f g x₀ :=
    le_csSup hb.2 ⟨objective f g xStar, ⟨xStar, ⟨hxStar_opt, hxStar_lvl⟩, rfl⟩, rfl⟩
  refine ⟨z, fun i ↦ ?_, by linarith⟩
  rw [congr_fun hz_eq i]
  exact hxStar_le i

end BoundedFiber

/-! ### Lyapunov key relation and polynomial rate inequality -/

section KeyRelation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma rhoSeq_pred_eq
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ z : E) {p : ℕ} (hp : 1 ≤ p) :
    ‖momentumT a b (p + 1) • accPGY f gradF g ℓ a b x₀ p -
        (momentumT a b (p + 1) - 1) • accPGX f gradF g ℓ a b x₀ p - z‖ ^ 2 =
      rhoSeq f gradF g ℓ a b x₀ (p - 1) z := by
  have htp_pos : momentumT a b (p + 1) ≠ 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [momentumT_succ a b (by omega)]
    have : 0 ≤ Real.sqrt (momentumT a b (m + 1) ^ 2 - a * momentumT a b (m + 1) + b) :=
      Real.sqrt_nonneg _
    linarith
  have hvec :
      momentumT a b (p + 1) • accPGY f gradF g ℓ a b x₀ p -
          (momentumT a b (p + 1) - 1) • accPGX f gradF g ℓ a b x₀ p - z =
        momentumT a b p • accPGX f gradF g ℓ a b x₀ p -
          (momentumT a b p - 1) • accPGX f gradF g ℓ a b x₀ (p - 1) - z := by
    rw [accPGY_of_one_le f gradF g ℓ a b x₀ hp, momentumGamma_of_one_le a b hp,
      smul_add, smul_smul, mul_div_cancel₀ _ htp_pos]
    module
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rw [hvec, rhoSeq_def, hsub]

private lemma key_relation_step
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) {p : ℕ} (hp : 1 ≤ p) {z : E} (hz : z ∈ effDomain g) :
    ℓ / 2 * (rhoSeq f gradF g ℓ a b x₀ p z - rhoSeq f gradF g ℓ a b x₀ (p - 1) z) +
      (ℓ - maxLipschitz L) / 2 * momentumT a b (p + 1) ^ 2 *
        ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 +
      (a * momentumT a b p - b + 1 / 4) * sigmaSeq f gradF g ℓ a b x₀ p z ≤
      momentumT a b p ^ 2 * sigmaSeq f gradF g ℓ a b x₀ p z -
        momentumT a b (p + 1) ^ 2 * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z := by
  have hs1 := sigmaSeq_succ_le hf_conv hf_lip hbot hconv hlsc hℓ_pos a b hx₀ p hz
  have hs2 := sigmaSeq_sub_succ_ge hf_conv hf_lip hbot hconv hlsc hℓ_pos a b hx₀ p z
  set tp1 := momentumT a b (p + 1)
  have htp1_ge : 1 ≤ tp1 := one_le_momentumT ha1 hb (by omega)
  have htp1_nonneg : 0 ≤ tp1 := zero_le_one.trans htp1_ge
  have htp1_sub_nonneg : 0 ≤ tp1 - 1 := sub_nonneg.2 htp1_ge
  set xp := accPGX f gradF g ℓ a b x₀ p
  set yp := accPGY f gradF g ℓ a b x₀ p
  set xp1 := accPGX f gradF g ℓ a b x₀ (p + 1)
  have hcomb1 :
      (tp1 - 1) * sigmaSeq f gradF g ℓ a b x₀ p z - tp1 * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z ≥
        ℓ / 2 * (tp1 * ‖xp1 - yp‖ ^ 2 +
          2 * inner ℝ (xp1 - yp) (tp1 • yp - (tp1 - 1) • xp - z)) +
        (ℓ - maxLipschitz L) / 2 * tp1 * ‖xp1 - yp‖ ^ 2 := by
    have hlin :
        2 * inner ℝ (xp1 - yp) (tp1 • yp - (tp1 - 1) • xp - z) =
          2 * inner ℝ (xp1 - yp) (yp - z) +
            (tp1 - 1) * (2 * inner ℝ (xp1 - yp) (yp - xp)) := by
      have hvec : tp1 • yp - (tp1 - 1) • xp - z = (yp - z) + (tp1 - 1) • (yp - xp) := by module
      rw [hvec, inner_add_right, inner_smul_right]
      ring
    have hm1 := mul_le_mul_of_nonneg_left hs2 htp1_sub_nonneg
    nlinarith
  have hcomb2 :
      tp1 ^ 2 * (sigmaSeq f gradF g ℓ a b x₀ p z - sigmaSeq f gradF g ℓ a b x₀ (p + 1) z) -
          tp1 * sigmaSeq f gradF g ℓ a b x₀ p z ≥
        ℓ / 2 * (‖tp1 • xp1 - tp1 • yp‖ ^ 2 +
          2 * inner ℝ (tp1 • xp1 - tp1 • yp) (tp1 • yp - ((tp1 - 1) • xp + z))) +
        (ℓ - maxLipschitz L) / 2 * tp1 ^ 2 * ‖xp1 - yp‖ ^ 2 := by
    have hm2 := mul_le_mul_of_nonneg_left hcomb1 htp1_nonneg
    have hnorm_sc : ‖tp1 • xp1 - tp1 • yp‖ ^ 2 = tp1 ^ 2 * ‖xp1 - yp‖ ^ 2 := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg htp1_nonneg, mul_pow]
    have hinner_sc :
        inner ℝ (tp1 • xp1 - tp1 • yp) (tp1 • yp - ((tp1 - 1) • xp + z)) =
          tp1 * inner ℝ (xp1 - yp) (tp1 • yp - (tp1 - 1) • xp - z) := by
      have hsub_v : tp1 • yp - ((tp1 - 1) • xp + z) = tp1 • yp - (tp1 - 1) • xp - z := by abel
      rw [← smul_sub, hsub_v, inner_smul_left, RCLike.conj_to_real]
    nlinarith
  have hpyth := norm_sub_sq_add_two_inner (tp1 • yp) (tp1 • xp1) ((tp1 - 1) • xp + z)
  have hrho_p : ‖tp1 • xp1 - ((tp1 - 1) • xp + z)‖ ^ 2 = rhoSeq f gradF g ℓ a b x₀ p z := by
    rw [rhoSeq_def]
    dsimp only [tp1, xp1, xp]
    congr 2; abel
  have hrho_pm1 : ‖tp1 • yp - ((tp1 - 1) • xp + z)‖ ^ 2 =
      rhoSeq f gradF g ℓ a b x₀ (p - 1) z := by
    have hsub_v : tp1 • yp - ((tp1 - 1) • xp + z) = tp1 • yp - (tp1 - 1) • xp - z := by abel
    rw [hsub_v]
    exact rhoSeq_pred_eq f gradF g ℓ a b x₀ z hp
  have htrec := momentumT_sq_sub_eq hb hp
  change momentumT a b p ^ 2 - tp1 ^ 2 + tp1 = a * momentumT a b p - b + 1 / 4 at htrec
  have htrec_sig := congrArg (· * sigmaSeq f gradF g ℓ a b x₀ p z) htrec
  rw [hpyth, hrho_p, hrho_pm1] at hcomb2
  linarith

private lemma coeff_Q1_ge
    {a b : ℝ} (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (k : ℕ) :
    polyQ1 a b (k : ℝ) ≤
      1 / (1 - a) * (momentumT a b (k + 1) ^ 2 - a * momentumT a b (k + 1) + (1 / 4 - b) * k) := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have htk : (1 - a) / 2 * (k : ℝ) + 1 ≤ momentumT a b (k + 1) := by
    have h := momentumT_ge ha1 hb1 (k := k + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith
  have hdiff_nonneg : 0 ≤ momentumT a b (k + 1) - ((1 - a) / 2 * (k : ℝ) + 1) := sub_nonneg.2 htk
  have hfact_nonneg : 0 ≤ momentumT a b (k + 1) + ((1 - a) / 2 * (k : ℝ) + 1) - a := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hquad : ((1 - a) / 2 * (k : ℝ) + 1) * ((1 - a) / 2 * (k : ℝ) + 1 - a) ≤
      momentumT a b (k + 1) * (momentumT a b (k + 1) - a) := by
    have hdiff_id :
        momentumT a b (k + 1) * (momentumT a b (k + 1) - a) -
          ((1 - a) / 2 * (k : ℝ) + 1) * ((1 - a) / 2 * (k : ℝ) + 1 - a) =
        (momentumT a b (k + 1) - ((1 - a) / 2 * (k : ℝ) + 1)) *
          (momentumT a b (k + 1) + ((1 - a) / 2 * (k : ℝ) + 1) - a) := by ring
    nlinarith [mul_nonneg hdiff_nonneg hfact_nonneg]
  have hpoly :
      1 / (1 - a) * (((1 - a) / 2 * (k : ℝ) + 1) * ((1 - a) / 2 * (k : ℝ) + 1 - a) +
        (1 / 4 - b) * (k : ℝ)) = polyQ1 a b (k : ℝ) := by
    rw [polyQ1_def]
    field_simp [h1a.ne']
    ring
  rw [← hpoly]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [show momentumT a b (k + 1) ^ 2 - a * momentumT a b (k + 1) =
    momentumT a b (k + 1) * (momentumT a b (k + 1) - a) by ring]

/-- Lemma 9 (`\label{thm:key relation}`): Lyapunov key inequality relating `(ℓ / 2) ‖x^0 - z‖^2`
to `σ_{k+1}(z)`, `‖x^{k+1} - x^k‖^2`, the weighted history `∑_{p=1}^k ‖x^p - x^{p-1}‖^2`,
`ρ_k(z)`, and `∑_{p=1}^k t_{p+1}^2 ‖x^{p+1} - y^{p+1}‖^2` for all `k ≥ 0` and `z ∈ effDomain g`. -/
theorem key_relation
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (k : ℕ) {z : E} (hz : z ∈ effDomain g) :
    1 / (1 - a) * (momentumT a b (k + 1) ^ 2 - a * momentumT a b (k + 1) + (1 / 4 - b) * k) *
        sigmaSeq f gradF g ℓ a b x₀ (k + 1) z +
      ℓ / (2 * (1 - a)) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
        (1 / 4 - b) * k) *
        ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 +
      ℓ / (2 * (1 - a)) * ∑ p ∈ Finset.Icc 1 k,
        (a ^ 2 * (momentumT a b p - 1) +
          (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
            momentumT a b p) *
        ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
      ℓ / 2 * rhoSeq f gradF g ℓ a b x₀ k z +
      (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 k,
        momentumT a b (p + 1) ^ 2 *
          ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 ≤
      ℓ / 2 * ‖x₀ - z‖ ^ 2 := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.2 ha1.ne'
  have h1a_pos : 0 < 1 - a := sub_pos.2 ha1
  have hbase : sigmaSeq f gradF g ℓ a b x₀ 1 z +
      ℓ / 2 * ‖accPGX f gradF g ℓ a b x₀ 1 - z‖ ^ 2 ≤ ℓ / 2 * ‖x₀ - z‖ ^ 2 := by
    have hs1 := sigmaSeq_succ_le hf_conv hf_lip hbot hconv hlsc hℓ_pos a b hx₀ 0 hz
    simp only [accPGY_zero, Nat.zero_add] at hs1
    have hpyth := norm_sub_sq_add_two_inner x₀ (accPGX f gradF g ℓ a b x₀ 1) z
    have hrem : 0 ≤ (ℓ - maxLipschitz L) / 2 * ‖accPGX f gradF g ℓ a b x₀ 1 - x₀‖ ^ 2 := by
      have : 0 ≤ ℓ - maxLipschitz L := sub_nonneg.2 hℓ
      positivity
    nlinarith
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, mul_zero, add_zero, Finset.Icc_eq_empty_of_lt zero_lt_one,
      Finset.sum_empty, rhoSeq_zero, Nat.zero_add, momentumT_one, one_pow]
    rw [mul_one, sub_self, mul_zero, mul_zero, zero_mul, add_zero, one_div_mul_cancel h1a, one_mul]
    exact hbase
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    have hstep_p : ∀ p ∈ Finset.Icc 1 k,
        ℓ / 2 * (rhoSeq f gradF g ℓ a b x₀ p z - rhoSeq f gradF g ℓ a b x₀ (p - 1) z) +
          (ℓ - maxLipschitz L) / 2 * momentumT a b (p + 1) ^ 2 *
            ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 +
          (a * momentumT a b p - b + 1 / 4) *
            (sigmaSeq f gradF g ℓ a b x₀ (k + 1) z +
              ℓ / 2 * (‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 -
                ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
                ∑ r ∈ Finset.Icc p k, 1 / momentumT a b r *
                  ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2)) ≤
          momentumT a b p ^ 2 * sigmaSeq f gradF g ℓ a b x₀ p z -
            momentumT a b (p + 1) ^ 2 * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z := by
      intro p hp
      obtain ⟨hp1, hpk⟩ := Finset.mem_Icc.1 hp
      have hs_step := key_relation_step hf_conv hf_lip hbot hconv hlsc hℓ_pos ha1 hb1 hx₀ hp1 hz
      have hs_k := sigmaSeq_sub_ge hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1 hx₀ hp1
        (Nat.le_succ_of_le hpk) z
      have hIco : Finset.Ico p (k + 1) = Finset.Icc p k := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco] at hs_k
      have hcoeff_nonneg : 0 ≤ a * momentumT a b p - b + 1 / 4 := by
        have htp_pos : 0 ≤ momentumT a b p := (momentumT_pos ha1 hb1 p).le
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hs_k hcoeff_nonneg
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hs_k hmul
      linarith
    have hsum := Finset.sum_le_sum hstep_p
    have htele_sig :
        ∑ p ∈ Finset.Icc 1 k,
          (momentumT a b p ^ 2 * sigmaSeq f gradF g ℓ a b x₀ p z -
            momentumT a b (p + 1) ^ 2 * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z) =
          sigmaSeq f gradF g ℓ a b x₀ 1 z -
            momentumT a b (k + 1) ^ 2 * sigmaSeq f gradF g ℓ a b x₀ (k + 1) z := by
      clear hstep_p hsum
      induction k, hk1 using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton, momentumT_one, one_pow, one_mul]
      | succ m hm ih =>
        have hm0 : m ≠ 0 := by omega
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hm0]
        ring
    have htele_rho :
        ∑ p ∈ Finset.Icc 1 k,
          (rhoSeq f gradF g ℓ a b x₀ p z - rhoSeq f gradF g ℓ a b x₀ (p - 1) z) =
          rhoSeq f gradF g ℓ a b x₀ k z - ‖accPGX f gradF g ℓ a b x₀ 1 - z‖ ^ 2 := by
      clear htele_sig hstep_p hsum
      induction k, hk1 using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, rhoSeq_zero]
      | succ m hm ih =>
        have hm0 : m ≠ 0 := by omega
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hIcc, Finset.sum_insert (by simp), hsub, ih hm0]
        ring
    have hcoeff_sum :
        ∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4) =
          1 / (1 - a) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
            (1 / 4 - b) * (k : ℝ)) := by
      have hIco : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_Ico_momentumT_eq ha1 hb1 (by omega)]
      simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      have hk_sub : ((k : ℝ) + 1 - 1) = (k : ℝ) := by ring
      rw [hk_sub]
      field_simp [h1a]
      ring
    have hdouble :
        ∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4) *
          (∑ r ∈ Finset.Icc p k, 1 / momentumT a b r *
            ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2) =
        ∑ p ∈ Finset.Icc 1 k,
          (∑ r ∈ Finset.Icc 1 p, (a * momentumT a b r - b + 1 / 4)) *
            (1 / momentumT a b p *
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2) := by
      simp_rw [Finset.mul_sum]
      have htri :
          ∑ p ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc p k,
            (a * momentumT a b p - b + 1 / 4) *
              (1 / momentumT a b r *
                ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2) =
          ∑ p ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 k,
            if p ≤ r then
              (a * momentumT a b p - b + 1 / 4) *
                (1 / momentumT a b r *
                  ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2)
            else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hp1, hpk⟩ := Finset.mem_Icc.1 hp
        rw [← Finset.sum_filter]
        congr 1
        ext r; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [htri, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.1 hr
      have hfilter : (Finset.Icc 1 k).filter (fun p ↦ p ≤ r) = Finset.Icc 1 r := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.sum_filter, hfilter, Finset.sum_mul]
    have hhist :
        ∑ p ∈ Finset.Icc 1 k,
          ((∑ r ∈ Finset.Icc 1 p, (a * momentumT a b r - b + 1 / 4)) *
            (1 / momentumT a b p) - (a * momentumT a b p - b + 1 / 4)) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 =
        1 / (1 - a) * ∑ p ∈ Finset.Icc 1 k,
          (a ^ 2 * (momentumT a b p - 1) +
            (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
              momentumT a b p) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp1, _⟩ := Finset.mem_Icc.1 hp
      have htp_pos : momentumT a b p ≠ 0 := (momentumT_pos ha1 hb1 p).ne'
      have hIco : Finset.Icc 1 p = insert p (Finset.Ico 1 p) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_Ico_momentumT_eq ha1 hb1 hp1]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp1, Nat.cast_one]
      congr 1
      field_simp [h1a, htp_pos]
      ring
    have hthird :
        ∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4) *
          (sigmaSeq f gradF g ℓ a b x₀ (k + 1) z +
            ℓ / 2 * (‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 -
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
              ∑ r ∈ Finset.Icc p k, 1 / momentumT a b r *
                ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2)) =
        (∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4)) *
          sigmaSeq f gradF g ℓ a b x₀ (k + 1) z +
        (∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4)) *
          (ℓ / 2 * ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2) -
        ℓ / 2 * ∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
        ℓ / 2 * ∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4) *
          (∑ r ∈ Finset.Icc p k, 1 / momentumT a b r *
            ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2) := by
      simp_rw [mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      have hcomm1 : ∀ p : ℕ,
          (a * momentumT a b p - b + 1 / 4) * (ℓ / 2) =
            ℓ / 2 * (a * momentumT a b p - b + 1 / 4) := fun p ↦ by ring
      simp_rw [hcomm1, mul_assoc, ← Finset.mul_sum]
      ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hthird, ← Finset.mul_sum,
      htele_sig, htele_rho, hcoeff_sum, hdouble] at hsum
    have hcombine :
        (∑ p ∈ Finset.Icc 1 k,
          (∑ r ∈ Finset.Icc 1 p, (a * momentumT a b r - b + 1 / 4)) *
            (1 / momentumT a b p *
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2)) -
        (∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2) =
        ∑ p ∈ Finset.Icc 1 k,
          ((∑ r ∈ Finset.Icc 1 p, (a * momentumT a b r - b + 1 / 4)) *
            (1 / momentumT a b p) - (a * momentumT a b p - b + 1 / 4)) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hhist] at hcombine
    have hsig_coeff :
        momentumT a b (k + 1) ^ 2 +
          1 / (1 - a) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
            (1 / 4 - b) * (k : ℝ)) =
        1 / (1 - a) * (momentumT a b (k + 1) ^ 2 - a * momentumT a b (k + 1) +
          (1 / 4 - b) * (k : ℝ)) := by
      field_simp [h1a]
      ring
    have hsig_coeff' := congrArg (· * sigmaSeq f gradF g ℓ a b x₀ (k + 1) z) hsig_coeff
    have hdiv_eq1 : ℓ / 2 * (1 / (1 - a)) = ℓ / (2 * (1 - a)) := by field_simp [h1a]
    have hdiv_eq1' := congrArg
      (· * ∑ p ∈ Finset.Icc 1 k,
        (a ^ 2 * (momentumT a b p - 1) +
          (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
            momentumT a b p) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2)
      hdiv_eq1
    have hcombine' :
        ℓ / 2 * ∑ p ∈ Finset.Icc 1 k,
            (∑ r ∈ Finset.Icc 1 p, (a * momentumT a b r - b + 1 / 4)) *
              (1 / momentumT a b p *
                ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2) -
          ℓ / 2 * ∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 =
        ℓ / (2 * (1 - a)) * ∑ p ∈ Finset.Icc 1 k,
          (a ^ 2 * (momentumT a b p - 1) +
            (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
              momentumT a b p) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 := by
      rw [← mul_sub, hcombine, ← mul_assoc, hdiv_eq1']
    have hdiv_eq2 :
        1 / (1 - a) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
          (1 / 4 - b) * (k : ℝ)) *
          (ℓ / 2 * ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2) =
        ℓ / (2 * (1 - a)) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
          (1 / 4 - b) * (k : ℝ)) *
          ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 := by
      field_simp [h1a]
    have hreassoc :
        ℓ / 2 * (rhoSeq f gradF g ℓ a b x₀ k z - ‖accPGX f gradF g ℓ a b x₀ 1 - z‖ ^ 2) +
          ∑ x ∈ Finset.Icc 1 k,
            (ℓ - maxLipschitz L) / 2 * momentumT a b (x + 1) ^ 2 *
              ‖accPGX f gradF g ℓ a b x₀ (x + 1) - accPGY f gradF g ℓ a b x₀ x‖ ^ 2 +
          (1 / (1 - a) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
            (1 / 4 - b) * (k : ℝ)) * sigmaSeq f gradF g ℓ a b x₀ (k + 1) z +
            1 / (1 - a) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
              (1 / 4 - b) * (k : ℝ)) *
              (ℓ / 2 * ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2) -
            ℓ / 2 * ∑ p ∈ Finset.Icc 1 k, (a * momentumT a b p - b + 1 / 4) *
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
            ℓ / 2 * ∑ p ∈ Finset.Icc 1 k,
              (∑ r ∈ Finset.Icc 1 p, (a * momentumT a b r - b + 1 / 4)) *
                (1 / momentumT a b p *
                  ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2)) +
          momentumT a b (k + 1) ^ 2 * sigmaSeq f gradF g ℓ a b x₀ (k + 1) z =
        1 / (1 - a) * (momentumT a b (k + 1) ^ 2 - a * momentumT a b (k + 1) +
          (1 / 4 - b) * (k : ℝ)) * sigmaSeq f gradF g ℓ a b x₀ (k + 1) z +
          ℓ / (2 * (1 - a)) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
            (1 / 4 - b) * (k : ℝ)) *
            ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 +
          ℓ / (2 * (1 - a)) * ∑ p ∈ Finset.Icc 1 k,
            (a ^ 2 * (momentumT a b p - 1) +
              (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
                momentumT a b p) *
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
          ℓ / 2 * rhoSeq f gradF g ℓ a b x₀ k z +
          (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 k,
            momentumT a b (p + 1) ^ 2 *
              ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 -
          ℓ / 2 * ‖accPGX f gradF g ℓ a b x₀ 1 - z‖ ^ 2 := by
      rw [← hcombine', ← hdiv_eq2, ← hsig_coeff']
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc]
      ring
    linarith

/-- Extended-real version of Lemma 9 (`\label{thm:key relation}`) valid for all `z : E`. -/
theorem key_relation_ereal
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (k : ℕ) (z : E) :
    (((1 / (1 - a) * (momentumT a b (k + 1) ^ 2 - a * momentumT a b (k + 1) +
        (1 / 4 - b) * k) : ℝ) : EReal)) *
        sigmaSeqEReal f gradF g ℓ a b x₀ (k + 1) z +
      ((ℓ / (2 * (1 - a)) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
          (1 / 4 - b) * k) *
          ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 +
        ℓ / (2 * (1 - a)) * ∑ p ∈ Finset.Icc 1 k,
          (a ^ 2 * (momentumT a b p - 1) +
            (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
              momentumT a b p) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
        ℓ / 2 * rhoSeq f gradF g ℓ a b x₀ k z +
        (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 k,
          momentumT a b (p + 1) ^ 2 *
            ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 : ℝ) : EReal) ≤
      ((ℓ / 2 * ‖x₀ - z‖ ^ 2 : ℝ) : EReal) := by
  by_cases hz : z ∈ effDomain g
  · have hxk1 :=
      accPGX_mem_effDomain (f := f) (gradF := gradF) hbot hconv hlsc hℓ_pos a b hx₀ (k + 1)
    rw [sigmaSeqEReal_eq_coe hbot hxk1 hz, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hkey := key_relation hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ k hz
    linarith
  · simp only [effDomain_def, Set.mem_ofPred_eq, not_forall, not_ne_iff] at hz
    obtain ⟨i, hgi⟩ := hz
    have hbot_eq : sigmaSeqEReal f gradF g ℓ a b x₀ (k + 1) z = ⊥ := by
      rw [eq_bot_iff]
      refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
      have hxk1 :=
        accPGX_mem_effDomain (f := f) (gradF := gradF) hbot hconv hlsc hℓ_pos a b hx₀ (k + 1)
      have hne_top : objective f g (accPGX f gradF g ℓ a b x₀ (k + 1)) i ≠ ⊤ := by
        rw [objective_def]; exact EReal.add_ne_top (EReal.coe_ne_top _) (hxk1 i)
      rw [erealDiff_of_ne_top hne_top,
        ← EReal.coe_toReal hne_top (objective_ne_bot hbot _ i)]
      simp [objective_def, hgi]
    have hcoeff_pos :
        0 < 1 / (1 - a) * (momentumT a b (k + 1) ^ 2 - a * momentumT a b (k + 1) +
          (1 / 4 - b) * k) := by
      have hq1 := one_le_polyQ1 ha1 hb2 (Nat.cast_nonneg k)
      have hge := coeff_Q1_ge ha1 hb1 k
      linarith
    rw [hbot_eq, EReal.coe_mul_bot_of_pos hcoeff_pos, EReal.bot_add]
    exact bot_le

private lemma coeff_Q2_ge
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (k : ℕ) :
    polyQ2 a b (k : ℝ) ≤
      1 / (1 - a) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
        (1 / 4 - b) * k) := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have htk : (1 - a) / 2 * (k : ℝ) + 1 ≤ momentumT a b (k + 1) := by
    have h := momentumT_ge ha1 hb1 (k := k + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hquad : ((1 - a) / 2 * (k : ℝ) + 1) * ((1 - a) / 2 * (k : ℝ)) ≤
      momentumT a b (k + 1) * (momentumT a b (k + 1) - 1) := by
    have h1 : 0 ≤ (1 - a) / 2 * (k : ℝ) := by positivity
    have h2 : (1 - a) / 2 * (k : ℝ) ≤ momentumT a b (k + 1) - 1 := by linarith
    exact mul_le_mul htk h2 h1 (by linarith)
  have hpoly :
      1 / (1 - a) * (a * (((1 - a) / 2 * (k : ℝ) + 1) * ((1 - a) / 2 * (k : ℝ))) +
        (1 / 4 - b) * (k : ℝ)) = polyQ2 a b (k : ℝ) := by
    rw [polyQ2_def]
    field_simp [h1a.ne']
    ring
  rw [← hpoly]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha_quad : a * (((1 - a) / 2 * (k : ℝ) + 1) * ((1 - a) / 2 * (k : ℝ))) ≤
      a * (momentumT a b (k + 1) * (momentumT a b (k + 1) - 1)) :=
    mul_le_mul_of_nonneg_left hquad ha0
  linarith [show momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1) =
    momentumT a b (k + 1) * (momentumT a b (k + 1) - 1) by ring]

private lemma coeff_P_ge
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {p : ℕ} (hp : 1 ≤ p) :
    polyP a (p : ℝ) ≤
      1 / (1 - a) * (a ^ 2 * (momentumT a b p - 1) +
        (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
          momentumT a b p) := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have htp1 : 1 ≤ momentumT a b p := one_le_momentumT ha1 hb1 hp
  have htp_pos : 0 < momentumT a b p := zero_lt_one.trans_le htp1
  have htp_le : momentumT a b p ≤ (p : ℝ) := momentumT_le_nat ha0 ha1 hb1 hb2 hp
  have hnum_nonneg : 0 ≤ (p : ℝ) - momentumT a b p + a * (momentumT a b p - 1) := by
    have : 0 ≤ (p : ℝ) - momentumT a b p := sub_nonneg.2 htp_le
    have : 0 ≤ a * (momentumT a b p - 1) := mul_nonneg ha0 (sub_nonneg.2 htp1)
    linarith
  have hrem_nonneg : 0 ≤ (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
      momentumT a b p := by
    have : 0 ≤ 1 / 4 - b := sub_nonneg.2 hb2
    positivity
  have hlin : a ^ 2 * ((1 - a) / 2 * ((p : ℝ) - 1)) ≤ a ^ 2 * (momentumT a b p - 1) := by
    have hstep : (1 - a) / 2 * ((p : ℝ) - 1) ≤ momentumT a b p - 1 := by
      have h := momentumT_ge ha1 hb1 hp
      linarith
    exact mul_le_mul_of_nonneg_left hstep (sq_nonneg a)
  have hpoly : polyP a (p : ℝ) = 1 / (1 - a) * (a ^ 2 * ((1 - a) / 2 * ((p : ℝ) - 1))) := by
    rw [polyP_def]
    field_simp [h1a.ne']
  calc
    polyP a (p : ℝ) = 1 / (1 - a) * (a ^ 2 * ((1 - a) / 2 * ((p : ℝ) - 1))) := hpoly
    _ ≤ 1 / (1 - a) * (a ^ 2 * (momentumT a b p - 1) +
        (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
          momentumT a b p) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith

private lemma coeff_Q3_ge
    {a b : ℝ} (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (p : ℕ) :
    polyQ3 a (p : ℝ) ≤ momentumT a b (p + 1) ^ 2 := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have htk : (1 - a) / 2 * (p : ℝ) + 1 ≤ momentumT a b (p + 1) := by
    have h := momentumT_ge ha1 hb1 (k := p + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith
  have hnonneg : 0 ≤ (1 - a) / 2 * (p : ℝ) + 1 := by positivity
  rw [polyQ3_def]
  nlinarith [sq_nonneg (momentumT a b (p + 1) - ((1 - a) / 2 * (p : ℝ) + 1))]

end KeyRelation

/-! ### Convergence rates `u_0(x^k) = O(1 / k^2)` and Remark 11 step-norm bounds -/

section ConvergenceRates

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι]

/-- Lemma 10 (`\label{thm:acc conv rate}`): polynomial-weighted Lyapunov rate bound for
Algorithm 3.1 (`\label{alg:acc-pgm general}`) under `HasBoundedLevelRadius f g x₀`. -/
theorem acc_conv_rate_bound [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) (k : ℕ) :
    ((polyQ1 a b (k : ℝ) : ℝ) : EReal) * meritFn f g (accPGX f gradF g ℓ a b x₀ (k + 1)) +
      ((ℓ / 2 * polyQ2 a b (k : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 +
        ℓ / 2 * ∑ p ∈ Finset.Icc 1 k, polyP a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
        (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 k, polyQ3 a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 : ℝ) : EReal) ≤
      ((ℓ * levelRadius f g x₀ / 2 : ℝ) : EReal) := by
  set xk1 := accPGX f gradF g ℓ a b x₀ (k + 1)
  have hxk1_dom : xk1 ∈ effDomain g := accPGX_mem_effDomain hbot hconv hlsc hℓ_pos a b hx₀ (k + 1)
  have hxk1_lvl : xk1 ∈ levelSet f g (objective f g x₀) := fun i ↦
    objective_accPGX_le_zero hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1 hx₀ (k + 1) i
  set tail : ℝ :=
    ℓ / 2 * polyQ2 a b (k : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 +
      ℓ / 2 * ∑ p ∈ Finset.Icc 1 k, polyP a (p : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
      (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 k, polyQ3 a (p : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2
  have hpoly_bound : ∀ {z : E}, z ∈ effDomain g → 0 ≤ sigmaSeq f gradF g ℓ a b x₀ (k + 1) z →
      polyQ1 a b (k : ℝ) * sigmaSeq f gradF g ℓ a b x₀ (k + 1) z + tail ≤ ℓ / 2 * ‖x₀ - z‖ ^ 2 := by
    intro z hz hsig_nonneg
    have hkey := key_relation hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ k hz
    have hq1 := mul_le_mul_of_nonneg_right (coeff_Q1_ge ha1 hb1 k) hsig_nonneg
    have hq2_step := mul_le_mul_of_nonneg_right (coeff_Q2_ge ha0 ha1 hb1 k)
      (sq_nonneg ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖)
    have h1a : 0 < 1 - a := sub_pos.2 ha1
    have hq2 : ℓ / 2 * polyQ2 a b (k : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 ≤
        ℓ / (2 * (1 - a)) * (a * (momentumT a b (k + 1) ^ 2 - momentumT a b (k + 1)) +
          (1 / 4 - b) * k) *
          ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hq2_step (by positivity : 0 ≤ ℓ / 2)
      rw [← mul_assoc] at hmul
      refine hmul.trans_eq ?_
      rw [← mul_assoc]
      congr 1
      field_simp [h1a.ne']
    have hp_sum :
        ℓ / 2 * ∑ p ∈ Finset.Icc 1 k, polyP a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 ≤
        ℓ / (2 * (1 - a)) * ∑ p ∈ Finset.Icc 1 k,
          (a ^ 2 * (momentumT a b p - 1) +
            (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
              momentumT a b p) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 := by
      have hsum_le : ∑ p ∈ Finset.Icc 1 k, polyP a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 ≤
          ∑ p ∈ Finset.Icc 1 k, (1 / (1 - a) * (a ^ 2 * (momentumT a b p - 1) +
            (1 / 4 - b) * ((p : ℝ) - momentumT a b p + a * (momentumT a b p - 1)) /
              momentumT a b p)) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (coeff_P_ge ha0 ha1 hb1 hb2 (Finset.mem_Icc.1 hp).1)
          (sq_nonneg ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖)
      simp_rw [mul_assoc (1 / (1 - a))] at hsum_le
      rw [← Finset.mul_sum] at hsum_le
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ℓ / 2)
      refine hmul.trans_eq ?_
      rw [← mul_assoc]
      congr 1
      field_simp [h1a.ne']
    have hq3_sum :
        (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 k, polyQ3 a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 ≤
        (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 k, momentumT a b (p + 1) ^ 2 *
          ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) ?_
      · exact mul_le_mul_of_nonneg_right (coeff_Q3_ge ha1 hb1 p) (sq_nonneg _)
      · have : 0 ≤ ℓ - maxLipschitz L := sub_nonneg.2 hℓ
        positivity
    have hrho_nonneg : 0 ≤ ℓ / 2 * rhoSeq f gradF g ℓ a b x₀ k z :=
      mul_nonneg (by positivity) (rhoSeq_nonneg f gradF g ℓ a b x₀ k z)
    dsimp only [tail]
    linarith
  have htail_le : tail ≤ ℓ * levelRadius f g x₀ / 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < 2 * ε / ℓ := by positivity
    obtain ⟨z, hz_le, hz_norm⟩ := exists_dominating_bounded_point hxk1_lvl hb hε'
    have hz_lvl : z ∈ levelSet f g (objective f g x₀) := fun i ↦ (hz_le i).trans (hxk1_lvl i)
    have hz_dom : z ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hz_lvl
    have hsig_nonneg : 0 ≤ sigmaSeq f gradF g ℓ a b x₀ (k + 1) z := by
      rw [sigmaSeq_def, Finset.le_inf'_iff]
      intro i _
      have hi := hz_le i
      rw [objective_eq_coe_of_mem_effDomain hbot hz_dom i,
        objective_eq_coe_of_mem_effDomain hbot hxk1_dom i, EReal.coe_le_coe_iff] at hi
      rw [objective_eq_coe_of_mem_effDomain hbot hz_dom i,
        objective_eq_coe_of_mem_effDomain hbot hxk1_dom i, EReal.toReal_coe, EReal.toReal_coe]
      linarith
    have hq1_nonneg : 0 ≤ polyQ1 a b (k : ℝ) * sigmaSeq f gradF g ℓ a b x₀ (k + 1) z :=
      mul_nonneg (zero_le_one.trans (one_le_polyQ1 ha1 hb2 (Nat.cast_nonneg k))) hsig_nonneg
    have hbnd := hpoly_bound hz_dom hsig_nonneg
    rw [norm_sub_rev] at hbnd
    have hmul : ℓ / 2 * ‖z - x₀‖ ^ 2 ≤ ℓ / 2 * (levelRadius f g x₀ + 2 * ε / ℓ) :=
      mul_le_mul_of_nonneg_left hz_norm (by positivity)
    have hcancel : ℓ / 2 * (levelRadius f g x₀ + 2 * ε / ℓ) = ℓ * levelRadius f g x₀ / 2 + ε := by
      field_simp [hℓ_pos.ne']
    linarith
  have hq1_pos : 0 < polyQ1 a b (k : ℝ) :=
    zero_lt_one.trans_le (one_le_polyQ1 ha1 hb2 (Nat.cast_nonneg k))
  rw [meritFn_eq_of_mem_effDomain hxk1_dom]
  have hsup_le : (⨆ w : E, Finset.univ.inf' Finset.univ_nonempty fun i ↦
      objective f g xk1 i - objective f g w i) ≤
      (((ℓ * levelRadius f g x₀ / 2 - tail) / polyQ1 a b (k : ℝ) : ℝ) : EReal) := by
    rw [iSup_le_iff]
    intro w
    by_cases hw_dom : w ∈ effDomain g
    · rw [Finset.inf'_le_iff]
      by_cases hall : ∀ i : ι,
          (objective f g xk1 i).toReal - (objective f g w i).toReal > 0
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i ↦ (objective f g xk1 i).toReal - (objective f g w i).toReal)
        refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
        have hw_lvl : w ∈ levelSet f g (objective f g x₀) := fun i ↦ by
          have hi := hall i
          have hlt_i : objective f g w i < objective f g xk1 i := by
            rw [objective_eq_coe_of_mem_effDomain hbot hw_dom i,
              objective_eq_coe_of_mem_effDomain hbot hxk1_dom i, EReal.coe_lt_coe_iff]
            rw [objective_eq_coe_of_mem_effDomain hbot hw_dom i,
              objective_eq_coe_of_mem_effDomain hbot hxk1_dom i, EReal.toReal_coe,
              EReal.toReal_coe] at hi
            linarith
          exact hlt_i.le.trans (hxk1_lvl i)
        have hmin_le : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
            (objective f g xk1 i).toReal - (objective f g w i).toReal) ≤
            (ℓ * levelRadius f g x₀ / 2 - tail) / polyQ1 a b (k : ℝ) := by
          rw [le_div_iff₀ hq1_pos, mul_comm]
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have hε' : 0 < 2 * ε / ℓ := by positivity
          obtain ⟨z, hz_le, hz_norm⟩ := exists_dominating_bounded_point hw_lvl hb hε'
          have hz_lvl : z ∈ levelSet f g (objective f g x₀) := fun i ↦ (hz_le i).trans (hw_lvl i)
          have hz_dom : z ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hz_lvl
          have hinf_le : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
              (objective f g xk1 i).toReal - (objective f g w i).toReal) ≤
              sigmaSeq f gradF g ℓ a b x₀ (k + 1) z := by
            rw [sigmaSeq_def, Finset.le_inf'_iff]
            intro i _
            have hi := hz_le i
            rw [objective_eq_coe_of_mem_effDomain hbot hz_dom i,
              objective_eq_coe_of_mem_effDomain hbot hw_dom i, EReal.coe_le_coe_iff] at hi
            have hle_w : (Finset.univ.inf' Finset.univ_nonempty fun j ↦
                (objective f g xk1 j).toReal - (objective f g w j).toReal) ≤
                (objective f g xk1 i).toReal - (objective f g w i).toReal :=
              Finset.inf'_le _ (Finset.mem_univ i)
            rw [objective_eq_coe_of_mem_effDomain hbot hz_dom i, EReal.toReal_coe]
            rw [objective_eq_coe_of_mem_effDomain hbot hw_dom i, EReal.toReal_coe] at hle_w
            linarith
          have hsig_pos : 0 < sigmaSeq f gradF g ℓ a b x₀ (k + 1) z := by
            have hpos_w : 0 < Finset.univ.inf' Finset.univ_nonempty fun i ↦
                (objective f g xk1 i).toReal - (objective f g w i).toReal :=
              (Finset.lt_inf'_iff _).2 fun i _ ↦ hall i
            exact hpos_w.trans_le hinf_le
          have hbnd := hpoly_bound hz_dom hsig_pos.le
          rw [norm_sub_rev] at hbnd
          have hmul : ℓ / 2 * ‖z - x₀‖ ^ 2 ≤ ℓ / 2 * (levelRadius f g x₀ + 2 * ε / ℓ) :=
            mul_le_mul_of_nonneg_left hz_norm (by positivity)
          have hcancel : ℓ / 2 * (levelRadius f g x₀ + 2 * ε / ℓ) =
              ℓ * levelRadius f g x₀ / 2 + ε := by
            field_simp [hℓ_pos.ne']
          have hmul_q : polyQ1 a b (k : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
              (objective f g xk1 i).toReal - (objective f g w i).toReal) ≤
              polyQ1 a b (k : ℝ) * sigmaSeq f gradF g ℓ a b x₀ (k + 1) z :=
            mul_le_mul_of_nonneg_left hinf_le hq1_pos.le
          linarith
        rw [hi₀] at hmin_le
        rw [objective_eq_coe_of_mem_effDomain hbot hxk1_dom i₀,
          objective_eq_coe_of_mem_effDomain hbot hw_dom i₀, EReal.toReal_coe,
          EReal.toReal_coe] at hmin_le
        rw [objective_eq_coe_of_mem_effDomain hbot hxk1_dom i₀,
          objective_eq_coe_of_mem_effDomain hbot hw_dom i₀, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hmin_le
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
        rw [objective_eq_coe_of_mem_effDomain hbot hxk1_dom i₀,
          objective_eq_coe_of_mem_effDomain hbot hw_dom i₀, EReal.toReal_coe,
          EReal.toReal_coe] at hi₀
        rw [objective_eq_coe_of_mem_effDomain hbot hxk1_dom i₀,
          objective_eq_coe_of_mem_effDomain hbot hw_dom i₀, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hrhs_nonneg : 0 ≤ (ℓ * levelRadius f g x₀ / 2 - tail) / polyQ1 a b (k : ℝ) :=
          div_nonneg (sub_nonneg.2 htail_le) hq1_pos.le
        linarith
    · simp only [effDomain_def, Set.mem_ofPred_eq, not_forall, not_ne_iff] at hw_dom
      obtain ⟨i₀, hgi₀⟩ := hw_dom
      rw [Finset.inf'_le_iff]
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      have hxk1_top : objective f g xk1 i₀ ≠ ⊤ := by
        rw [objective_def]; exact EReal.add_ne_top (EReal.coe_ne_top _) (hxk1_dom i₀)
      have hxk1_bot : objective f g xk1 i₀ ≠ ⊥ := objective_ne_bot hbot xk1 i₀
      cases hx : objective f g xk1 i₀ with
      | bot => exact absurd hx hxk1_bot
      | top => exact absurd hx hxk1_top
      | coe r =>
        simp [objective_def, hgi₀]
  have hmul_ereal :
      ((polyQ1 a b (k : ℝ) : ℝ) : EReal) *
          (⨆ w : E, Finset.univ.inf' Finset.univ_nonempty fun i ↦
            objective f g xk1 i - objective f g w i) ≤
        ((polyQ1 a b (k : ℝ) : ℝ) : EReal) *
          (((ℓ * levelRadius f g x₀ / 2 - tail) / polyQ1 a b (k : ℝ) : ℝ) : EReal) :=
    mul_le_mul_of_nonneg_left hsup_le (EReal.coe_nonneg.2 hq1_pos.le)
  rw [← EReal.coe_mul, mul_div_cancel₀ _ hq1_pos.ne'] at hmul_ereal
  calc
    ((polyQ1 a b (k : ℝ) : ℝ) : EReal) *
        (⨆ w : E, Finset.univ.inf' Finset.univ_nonempty fun i ↦
          objective f g xk1 i - objective f g w i) + ((tail : ℝ) : EReal) ≤
      (((ℓ * levelRadius f g x₀ / 2 - tail : ℝ) : EReal)) + ((tail : ℝ) : EReal) :=
        add_le_add_left hmul_ereal _
    _ = ((ℓ * levelRadius f g x₀ / 2 : ℝ) : EReal) := by
        rw [← EReal.coe_add, sub_add_cancel]

/-- Finiteness and explicit `1 / Q_1(k - 1)` bound on `u_0(x^k)` for `k ≥ 1`:
`meritFn f g (accPGX ... k) ≤ ((ℓ * levelRadius f g x₀ / (2 * polyQ1 a b (k - 1)) : ℝ) : EReal)`. -/
theorem meritFn_accPGX_le_div_polyQ1 [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    meritFn f g (accPGX f gradF g ℓ a b x₀ k) ≤
      ((ℓ * levelRadius f g x₀ / (2 * polyQ1 a b ((k - 1 : ℕ) : ℝ)) : ℝ) : EReal) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one]
  have hrate :=
    acc_conv_rate_bound hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb m
  have hq1_pos : 0 < polyQ1 a b (m : ℝ) :=
    zero_lt_one.trans_le (one_le_polyQ1 ha1 hb2 (Nat.cast_nonneg m))
  have htail_nonneg :
      0 ≤ ℓ / 2 * polyQ2 a b (m : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (m + 1) - accPGX f gradF g ℓ a b x₀ m‖ ^ 2 +
        ℓ / 2 * ∑ p ∈ Finset.Icc 1 m, polyP a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
        (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 m, polyQ3 a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 := by
    have hq2 := polyQ2_nonneg ha0 ha1 hb2 (Nat.cast_nonneg m)
    have hp_sum : 0 ≤ ∑ p ∈ Finset.Icc 1 m, polyP a (p : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 :=
      Finset.sum_nonneg fun p hp ↦
        mul_nonneg (polyP_nonneg a (Finset.mem_Icc.1 hp).1) (sq_nonneg _)
    have hq3_sum : 0 ≤ ∑ p ∈ Finset.Icc 1 m, polyQ3 a (p : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 :=
      Finset.sum_nonneg fun p _ ↦
        mul_nonneg (zero_le_one.trans (one_le_polyQ3 ha1 (Nat.cast_nonneg p))) (sq_nonneg _)
    have hdiff : 0 ≤ ℓ - maxLipschitz L := sub_nonneg.2 hℓ
    positivity
  have hmul_le :
      ((polyQ1 a b (m : ℝ) : ℝ) : EReal) * meritFn f g (accPGX f gradF g ℓ a b x₀ (m + 1)) ≤
        ((ℓ * levelRadius f g x₀ / 2 : ℝ) : EReal) := by
    have h0 : ((polyQ1 a b (m : ℝ) : ℝ) : EReal) *
        meritFn f g (accPGX f gradF g ℓ a b x₀ (m + 1)) + (0 : EReal) ≤
        ((ℓ * levelRadius f g x₀ / 2 : ℝ) : EReal) :=
      (add_le_add_right (EReal.coe_nonneg.2 htail_nonneg) _).trans hrate
    simpa only [add_zero] using h0
  have hinv_pos : 0 < (polyQ1 a b (m : ℝ))⁻¹ := inv_pos.2 hq1_pos
  have hmul_inv := mul_le_mul_of_nonneg_left hmul_le (EReal.coe_nonneg.2 hinv_pos.le)
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hq1_pos.ne', EReal.coe_one, one_mul,
    ← EReal.coe_mul] at hmul_inv
  refine hmul_inv.trans_eq ?_
  congr 1
  field_simp [hq1_pos.ne']

/-- Theorem 3 (`\label{thm:conv rate}`): for classical FISTA parameters `(a, b) = (0, 1 / 4)`,
`u_0(x^k) ≤ 2 ℓ R / (k + 1)^2` for all `k ≥ 1`. -/
theorem meritFn_accPGX_zero_quarter_le [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    meritFn f g (accPGX f gradF g ℓ 0 (1 / 4) x₀ k) ≤
      ((2 * ℓ * levelRadius f g x₀ / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) := by
  have h := meritFn_accPGX_le_div_polyQ1 hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
    le_rfl zero_lt_one (by norm_num) le_rfl hx₀ hb hk
  refine h.trans_eq ?_
  congr 1
  rw [polyQ1_zero_quarter, Nat.cast_sub hk, Nat.cast_one]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.lt_of_lt_of_le zero_lt_one hk)
  have h1 : 2 * (((k : ℝ) - 1 + 2) ^ 2 / 4) = ((k : ℝ) + 1) ^ 2 / 2 := by ring
  have hd2 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [h1]
  field_simp [hd2]

/-- Theorem 5 (ii) (`\label{thm:main theomrem of stepsize section:O(1/k2)}`), explicit bound:
`meritFn f g (accPGX ... k) ≤ ((10 * ℓ * levelRadius f g x₀ / ((1 - a) * k ^ 2) : ℝ) : EReal)`
for all `k ≥ 1`. -/
theorem meritFn_accPGX_le [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    meritFn f g (accPGX f gradF g ℓ a b x₀ k) ≤
      ((10 * ℓ * levelRadius f g x₀ / ((1 - a) * (k : ℝ) ^ 2) : ℝ) : EReal) := by
  have h := meritFn_accPGX_le_div_polyQ1 hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
    ha0 ha1 hb1 hb2 hx₀ hb hk
  refine h.trans ?_
  rw [EReal.coe_le_coe_iff]
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.lt_of_lt_of_le zero_lt_one hk)
  have hR_nonneg : 0 ≤ levelRadius f g x₀ := levelRadius_nonneg hb
  have hLR_nonneg : 0 ≤ ℓ * levelRadius f g x₀ := mul_nonneg hℓ_pos.le hR_nonneg
  have hq1_ge : (1 - a) / 4 * ((k : ℝ) - 1) ^ 2 + 1 ≤ polyQ1 a b ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    exact polyQ1_ge_quad ha1 hb2 (sub_nonneg.2 (Nat.one_le_cast.2 hk))
  have hquad_k : (1 - a) * (k : ℝ) ^ 2 ≤ 20 * polyQ1 a b ((k - 1 : ℕ) : ℝ) := by
    have hsq : (0 : ℝ) ≤ (2 * (k : ℝ) - 5 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hq1_pos : 0 < polyQ1 a b ((k - 1 : ℕ) : ℝ) :=
    zero_lt_one.trans_le (one_le_polyQ1 ha1 hb2 (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Theorem 5 (ii) (`\label{thm:main theomrem of stepsize section:O(1/k2)}`):
`(meritFn f g (accPGX ... k)).toReal = O(1 / k^2)` as `k → ∞`
under `HasBoundedLevelRadius f g x₀`. -/
theorem isBigO_meritFn_accPGX [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) :
    (fun k : ℕ ↦ (meritFn f g (accPGX f gradF g ℓ a b x₀ k)).toReal) =O[atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hR_nonneg : 0 ≤ levelRadius f g x₀ := levelRadius_nonneg hb
  refine ⟨10 * ℓ * levelRadius f g x₀ / (1 - a), Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.lt_of_lt_of_le zero_lt_one hk)
  have h0 : 0 ≤ (meritFn f g (accPGX f gradF g ℓ a b x₀ k)).toReal :=
    EReal.toReal_nonneg (meritFn_nonneg hbot _)
  have hle := meritFn_accPGX_le hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb hk
  have htop : meritFn f g (accPGX f gradF g ℓ a b x₀ k) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hreal : (meritFn f g (accPGX f gradF g ℓ a b x₀ k)).toReal ≤
      10 * ℓ * levelRadius f g x₀ / ((1 - a) * (k : ℝ) ^ 2) := by
    rw [← EReal.coe_toReal htop (ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
      (meritFn_nonneg hbot _))), EReal.coe_le_coe_iff] at hle
    exact hle
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
  refine hreal.trans_eq ?_
  field_simp [h1a.ne', hk_pos.ne']

/-- Remark 11 (i): when `a > 0`, `‖x^{k+1} - x^k‖^2 ≤ 4 R / (a (1 - a) k^2)`
for all `k ≥ 1`. -/
theorem norm_sub_accPGX_sq_le [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 ≤
      4 * levelRadius f g x₀ / (a * (1 - a) * (k : ℝ) ^ 2) := by
  have hrate :=
    acc_conv_rate_bound hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0.le ha1 hb1 hb2 hx₀ hb k
  have hq1_term : (0 : EReal) ≤
      ((polyQ1 a b (k : ℝ) : ℝ) : EReal) * meritFn f g (accPGX f gradF g ℓ a b x₀ (k + 1)) :=
    mul_nonneg (EReal.coe_nonneg.2 (zero_le_one.trans (one_le_polyQ1 ha1 hb2 (Nat.cast_nonneg k))))
      (meritFn_nonneg hbot _)
  have hp_sum : 0 ≤ ∑ p ∈ Finset.Icc 1 k, polyP a (p : ℝ) *
      ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 :=
    Finset.sum_nonneg fun p hp ↦
      mul_nonneg (polyP_nonneg a (Finset.mem_Icc.1 hp).1) (sq_nonneg _)
  have hq3_sum : 0 ≤ ∑ p ∈ Finset.Icc 1 k, polyQ3 a (p : ℝ) *
      ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ ↦
      mul_nonneg (zero_le_one.trans (one_le_polyQ3 ha1 (Nat.cast_nonneg p))) (sq_nonneg _)
  have hdiff : 0 ≤ ℓ - maxLipschitz L := sub_nonneg.2 hℓ
  have h0 :
      (0 : EReal) + ((ℓ / 2 * polyQ2 a b (k : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 : ℝ) : EReal) ≤
        ((ℓ * levelRadius f g x₀ / 2 : ℝ) : EReal) := by
    refine (add_le_add hq1_term (EReal.coe_le_coe_iff.2 ?_)).trans hrate
    linarith [show 0 ≤ ℓ / 2 * ∑ p ∈ Finset.Icc 1 k, polyP a (p : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 by positivity,
      show 0 ≤ (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 k, polyQ3 a (p : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 by positivity]
  rw [zero_add, EReal.coe_le_coe_iff] at h0
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.lt_of_lt_of_le zero_lt_one hk)
  have hq2 := polyQ2_ge_quad ha0.le ha1 hb2 (Nat.cast_nonneg k)
  have hd_nonneg : 0 ≤ ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 :=
    sq_nonneg _
  have hq2_mul :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2 hd_nonneg) (by positivity : 0 ≤ ℓ / 2)
  have hassoc1 :
      ℓ / 2 * (polyQ2 a b (k : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2) =
        ℓ / 2 * polyQ2 a b (k : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 := by ring
  rw [hassoc1] at hq2_mul
  have hmul8 :
      ℓ * (‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 *
        (a * (1 - a) * (k : ℝ) ^ 2)) =
      8 * (ℓ / 2 * (a * (1 - a) / 4 * (k : ℝ) ^ 2 *
        ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2)) := by ring
  have h8a := mul_le_mul_of_nonneg_left hq2_mul (by norm_num : (0 : ℝ) ≤ 8)
  have h8b := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 8)
  have hcancel :
      ℓ * (‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 *
          (a * (1 - a) * (k : ℝ) ^ 2)) ≤ ℓ * (4 * levelRadius f g x₀) := by
    rw [hmul8]
    linarith
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left hcancel hℓ_pos

/-- Remark 11 (i): when `a > 0`, `‖x^{k+1} - x^k‖^2 = O(1 / k^2)` as `k → ∞` under
`HasBoundedLevelRadius f g x₀`. -/
theorem isBigO_norm_sub_accPGX_sq [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) :
    (fun k : ℕ ↦
        ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2) =O[atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hR_nonneg : 0 ≤ levelRadius f g x₀ := levelRadius_nonneg hb
  refine ⟨4 * levelRadius f g x₀ / (a * (1 - a)), Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.lt_of_lt_of_le zero_lt_one hk)
  have hle := norm_sub_accPGX_sq_le hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
    ha0 ha1 hb1 hb2 hx₀ hb hk
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine hle.trans_eq ?_
  field_simp [ha0.ne', h1a.ne', hk_pos.ne']

/-- Remark 11 (ii): when `a > 0`, the series `∑_{k=0}^∞ k ‖x^{k+1} - x^k‖^2` converges. -/
theorem summable_mul_norm_sub_accPGX_sq [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) :
    Summable fun k : ℕ ↦
      (k : ℝ) * ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 := by
  refine summable_of_sum_range_le (c := 2 * levelRadius f g x₀ / a ^ 2)
    (fun k ↦ by positivity) fun n ↦ ?_
  have hrate :=
    acc_conv_rate_bound hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0.le ha1 hb1 hb2 hx₀ hb n
  have hq1_term : (0 : EReal) ≤
      ((polyQ1 a b (n : ℝ) : ℝ) : EReal) * meritFn f g (accPGX f gradF g ℓ a b x₀ (n + 1)) :=
    mul_nonneg (EReal.coe_nonneg.2 (zero_le_one.trans (one_le_polyQ1 ha1 hb2 (Nat.cast_nonneg n))))
      (meritFn_nonneg hbot _)
  have hq2 := polyQ2_nonneg ha0.le ha1 hb2 (Nat.cast_nonneg n)
  have hq3_sum : 0 ≤ ∑ p ∈ Finset.Icc 1 n, polyQ3 a (p : ℝ) *
      ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ ↦
      mul_nonneg (zero_le_one.trans (one_le_polyQ3 ha1 (Nat.cast_nonneg p))) (sq_nonneg _)
  have hdiff : 0 ≤ ℓ - maxLipschitz L := sub_nonneg.2 hℓ
  have h0 :
      (0 : EReal) + ((ℓ / 2 * ∑ p ∈ Finset.Icc 1 n, polyP a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 : ℝ) : EReal) ≤
        ((ℓ * levelRadius f g x₀ / 2 : ℝ) : EReal) := by
    refine (add_le_add hq1_term (EReal.coe_le_coe_iff.2 ?_)).trans hrate
    linarith [show 0 ≤ ℓ / 2 * polyQ2 a b (n : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ (n + 1) - accPGX f gradF g ℓ a b x₀ n‖ ^ 2 by positivity,
      show 0 ≤ (ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 n, polyQ3 a (p : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 by positivity]
  rw [zero_add, EReal.coe_le_coe_iff] at h0
  have hshift :
      ∑ p ∈ Finset.Icc 1 n, polyP a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 =
        a ^ 2 / 2 * ∑ k ∈ Finset.range n,
          (k : ℝ) * ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p _ ↦ p - 1)
      (fun p hp ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hp; omega))
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by have := Finset.mem_Icc.1 hp₁; have := Finset.mem_Icc.1 hp₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hk; omega⟩,
        Nat.add_sub_cancel k 1⟩)
      (fun p hp ↦ ?_)
    have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
    have hsucc : p - 1 + 1 = p := Nat.sub_add_cancel hp1
    rw [hsucc, Nat.cast_sub hp1, Nat.cast_one, polyP_def]
    ring
  rw [hshift] at h0
  rw [le_div_iff₀ (sq_pos_of_pos ha0)]
  have hcancel : ℓ * ((∑ k ∈ Finset.range n,
      (k : ℝ) * ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGX f gradF g ℓ a b x₀ k‖ ^ 2) * a ^ 2) ≤
      ℓ * (2 * levelRadius f g x₀) := by linarith
  exact le_of_mul_le_mul_left hcancel hℓ_pos

/-- Remark 11 (iii): when `ℓ > L`, the series `∑_{k=0}^∞ (k + 1)^2 ‖x^{k+2} - y^{k+2}‖^2`
converges. -/
theorem summable_sq_mul_norm_sub_accPGY_sq [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L < ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) :
    Summable fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 *
        ‖accPGX f gradF g ℓ a b x₀ (k + 2) - accPGY f gradF g ℓ a b x₀ (k + 1)‖ ^ 2 := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hdiff_pos : 0 < ℓ - maxLipschitz L := sub_pos.2 hℓ
  refine summable_of_sum_range_le
    (c := 4 * ℓ * levelRadius f g x₀ / ((ℓ - maxLipschitz L) * (1 - a) ^ 2))
    (fun k ↦ by positivity) fun n ↦ ?_
  have hrate :=
    acc_conv_rate_bound hf_conv hf_lip hbot hconv hlsc hℓ.le hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb n
  have hq1_term : (0 : EReal) ≤
      ((polyQ1 a b (n : ℝ) : ℝ) : EReal) * meritFn f g (accPGX f gradF g ℓ a b x₀ (n + 1)) :=
    mul_nonneg (EReal.coe_nonneg.2 (zero_le_one.trans (one_le_polyQ1 ha1 hb2 (Nat.cast_nonneg n))))
      (meritFn_nonneg hbot _)
  have hq2 := polyQ2_nonneg ha0 ha1 hb2 (Nat.cast_nonneg n)
  have hp_sum : 0 ≤ ∑ p ∈ Finset.Icc 1 n, polyP a (p : ℝ) *
      ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 :=
    Finset.sum_nonneg fun p hp ↦
      mul_nonneg (polyP_nonneg a (Finset.mem_Icc.1 hp).1) (sq_nonneg _)
  have h0 :
      (0 : EReal) + (((ℓ - maxLipschitz L) / 2 * ∑ p ∈ Finset.Icc 1 n, polyQ3 a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 : ℝ) : EReal) ≤
        ((ℓ * levelRadius f g x₀ / 2 : ℝ) : EReal) := by
    refine (add_le_add hq1_term (EReal.coe_le_coe_iff.2 ?_)).trans hrate
    linarith [show 0 ≤ ℓ / 2 * polyQ2 a b (n : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ (n + 1) - accPGX f gradF g ℓ a b x₀ n‖ ^ 2 by positivity,
      show 0 ≤ ℓ / 2 * ∑ p ∈ Finset.Icc 1 n, polyP a (p : ℝ) *
        ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 by positivity]
  rw [zero_add, EReal.coe_le_coe_iff] at h0
  have hreindex :
      ∑ k ∈ Finset.range n, polyQ3 a ((k : ℝ) + 1) *
          ‖accPGX f gradF g ℓ a b x₀ (k + 2) - accPGY f gradF g ℓ a b x₀ (k + 1)‖ ^ 2 =
        ∑ p ∈ Finset.Icc 1 n, polyQ3 a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hk; omega⟩)
      (fun k₁ _ k₂ _ heq ↦ by omega)
      (fun p hp ↦ ⟨p - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hp; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.1 hp).1⟩)
      (fun k _ ↦ ?_)
    rw [Nat.cast_add, Nat.cast_one]
  have hshift :
      (1 - a) ^ 2 / 4 * ∑ k ∈ Finset.range n,
          ((k : ℝ) + 1) ^ 2 *
            ‖accPGX f gradF g ℓ a b x₀ (k + 2) - accPGY f gradF g ℓ a b x₀ (k + 1)‖ ^ 2 ≤
        ∑ p ∈ Finset.Icc 1 n, polyQ3 a (p : ℝ) *
          ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGY f gradF g ℓ a b x₀ p‖ ^ 2 := by
    rw [← hreindex, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hq3_lb : (1 - a) ^ 2 / 4 * ((k : ℝ) + 1) ^ 2 ≤ polyQ3 a ((k : ℝ) + 1) := by
      rw [polyQ3_def]
      have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hq3_lb (sq_nonneg
      (‖accPGX f gradF g ℓ a b x₀ (k + 2) - accPGY f gradF g ℓ a b x₀ (k + 1)‖))
    linarith
  have hmul_sum := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ (ℓ - maxLipschitz L) / 2)
  have hcancel :
      (ℓ - maxLipschitz L) * ((∑ k ∈ Finset.range n,
          ((k : ℝ) + 1) ^ 2 *
            ‖accPGX f gradF g ℓ a b x₀ (k + 2) - accPGY f gradF g ℓ a b x₀ (k + 1)‖ ^ 2) *
        (1 - a) ^ 2) ≤ 4 * ℓ * levelRadius f g x₀ := by linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Remark 11 (iii): when `ℓ > L`, the series `∑_{k=1}^∞ k^2 ‖x^k - y^k‖^2` converges, indexed
from `k = 0` as `∑_{k=0}^∞ (k + 1)^2 ‖x^{k+1} - y^{k+1}‖^2`. -/
theorem summable_sq_mul_norm_sub_accPGY_sq_succ [CompleteSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L < ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) :
    Summable fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 *
        ‖accPGX f gradF g ℓ a b x₀ (k + 1) - accPGY f gradF g ℓ a b x₀ k‖ ^ 2 := by
  rw [← summable_nat_add_iff 1]
  have hsum := (summable_sq_mul_norm_sub_accPGY_sq hf_conv hf_lip hbot hconv hlsc
    hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb).mul_left 4
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hsum
  simp only [Nat.cast_add, Nat.cast_one]
  have hsq : (((m : ℝ) + 1) + 1) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end ConvergenceRates

end Papers.arxiv_2205_05262

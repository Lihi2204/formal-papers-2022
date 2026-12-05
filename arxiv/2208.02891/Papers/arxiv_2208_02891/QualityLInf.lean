module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import Papers.arxiv_2208_02891.WeightedSobolev

import Papers.arxiv_2208_02891.JacobiEstimates
import Papers.arxiv_2208_02891.JacobiProjectionAPI
import Papers.arxiv_2208_02891.JacobiSobolevDecay
import Papers.arxiv_2208_02891.MoebiusProjection
import Papers.arxiv_2208_02891.MultivariateBesselSobolev
import Papers.arxiv_2208_02891.QualityL2
import Papers.arxiv_2208_02891.Stability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform `L^∞` Quality Estimate (`arXiv:2208.02891`)

This module formalizes the uniform `L^∞(I^d)` approximation estimate of Theorem 3
(`\label{th:quality}`, lines 1303–1309) of `arXiv:2208.02891` under standard Lean axioms.

Because `\Pi_{N,m}(T_m f) = \Pi_{N,m}(f)` can fail on sub-orders and `D(N, \alpha)` only
bounds basis polynomials of degree `≤ N`, we establish an unconditional coordinatewise envelope
`|(pTilde α k).eval t| ≤ E₁ (1 + k)^{α + 1/2}` and split the exponent `β := α + 1/2 - (s + d/2)`
into three regimes:

1. `β < -1`: we bridge `f - T_m f` through the `L^∞`-bounded Möbius ANOVA projection `moebiusProj`,
   apply the Weierstrass M-test projection tail `norm_sub_jacobiProj_le_tsum_on_Icc` to both
   `Q_m(f - T_m f)` and `T_m f`, and bound the tail sum via `(N + 1)^{β + 1}` and `DConst`.
2. `-1 < β`: we apply `hasSum_torusFourier_of_memWeightedSobolev` for `‖f‖_∞` and sum the
   polynomial envelope directly over `KNmdFinset d N m` to obtain `(N + 1)^{m (β + 1)}`, absorbed
   by `(DConst N α)^m (m / (N + 1))^{r - m}`.
3. `β = -1`: since `α = r - 3/2 > 1/2 ≥ 0`, `summable_tsum_prod_rpow_norm_sq_jacobiCoeff_le`
   applies and Cauchy–Schwarz against `∑' k, ∏ j, (1 + k_j)^{-2}` yields an unconditional
   `sobolevNorm` bound absorbed by `(DConst N α)^m (m / (N + 1))^{r - m}`.

## Main declarations

* `Papers.arxiv_2208_02891.norm_sub_jacobiProj_le`,
  `Papers.arxiv_2208_02891.abs_sub_jacobiProjReal_le`,
  `Papers.arxiv_2208_02891.jacobiProjReal_sub_eq_complex_sub`:
  Theorem 3 uniform `L^∞(I^d)` projection error bounds.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 1288–1422):
  `\label{th:quality}` (`L^∞` estimate).
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators Nat
open MeasureTheory Polynomial

noncomputable section

/-! ### 1. Coordinatewise Polynomial Envelope and `DConst` Dominance Helpers -/

section EnvelopeAndDConst

private def pTildeEnvelopeConst (α : ℝ) : ℝ :=
  max (Real.sqrt (hAlpha α 0))⁻¹ (max (2 / Real.sqrt Real.pi) (etaAlpha α))

private lemma pTildeEnvelopeConst_pos {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) :
    0 < pTildeEnvelopeConst α := by
  have hh_pos : 0 < hAlpha α 0 := hAlpha_pos (by linarith) 0
  have hinv_pos : 0 < (Real.sqrt (hAlpha α 0))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hh_pos)
  exact lt_of_lt_of_le hinv_pos (le_max_left _ _)

private lemma abs_pTilde_le_envelope {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(pTilde α k).eval t| ≤ pTildeEnvelopeConst α * (1 + (k : ℝ)) ^ (α + 1 / 2) := by
  have ha12 : 0 ≤ α + 1 / 2 := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pTilde_eval, Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one,
      Nat.cast_zero, add_zero, Real.one_rpow]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact le_max_left _ _
  · rcases eq_or_lt_of_le hα with rfl | hα_gt
    · have h1 : |(pTilde (-(1 / 2 : ℝ)) k).eval t| ≤ 2 / Real.sqrt Real.pi :=
        abs_pTilde_neg_half_le hk ht
      have h2 : 2 / Real.sqrt Real.pi ≤ pTildeEnvelopeConst (-(1 / 2 : ℝ)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h3 : (-(1 / 2 : ℝ)) + 1 / 2 = 0 := by norm_num
      rw [h3, Real.rpow_zero, mul_one]
      exact h1.trans h2
    · have hpt := abs_pTilde_pos_le hα_gt hk ht
      have h1 : etaAlpha α ≤ pTildeEnvelopeConst α :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h2 : (k : ℝ) ^ (α + 1 / 2) ≤ (1 + (k : ℝ)) ^ (α + 1 / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) ha12
      exact hpt.trans (mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (pTildeEnvelopeConst_pos hα).le)

private lemma abs_anovaProdPoly_le_prod_envelope (d : ℕ) {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (k : Fin d → ℕ) {x : Fin d → ℝ} (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) :
    |anovaProdPoly d α k x| ≤
      (pTildeEnvelopeConst α) ^ d * ∏ i : Fin d, (1 + (k i : ℝ)) ^ (α + 1 / 2) := by
  rw [anovaProdPoly_def, Finset.abs_prod]
  calc
    ∏ i : Fin d, |(pTilde α (k i)).eval (x i)|
        ≤ ∏ i : Fin d, (pTildeEnvelopeConst α * (1 + (k i : ℝ)) ^ (α + 1 / 2)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun i _ ↦ abs_pTilde_le_envelope hα (k i) (hx i)
    _ = (pTildeEnvelopeConst α) ^ d * ∏ i : Fin d, (1 + (k i : ℝ)) ^ (α + 1 / 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma nat_add_one_rpow_le_DConst {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    (hα : -(1 / 2 : ℝ) ≤ α) :
    ((N : ℝ) + 1) ^ (α + 1 / 2) ≤ 2 ^ (α + 1 / 2) * DConst N α := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · rw [DConst_neg_half, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero,
      Real.rpow_zero, one_mul]
    norm_num
  · rw [DConst_of_ne_neg_half N hα_gt.ne']
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have ha12 : 0 ≤ α + 1 / 2 := by linarith
    have hN_add : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have hpow : ((N : ℝ) + 1) ^ (α + 1 / 2) ≤ 2 ^ (α + 1 / 2) * (N : ℝ) ^ (α + 1 / 2) := by
      calc ((N : ℝ) + 1) ^ (α + 1 / 2)
          ≤ (2 * (N : ℝ)) ^ (α + 1 / 2) := Real.rpow_le_rpow (by positivity) hN_add ha12
        _ = 2 ^ (α + 1 / 2) * (N : ℝ) ^ (α + 1 / 2) :=
          Real.mul_rpow zero_le_two (Nat.cast_nonneg N)
    have hpi : (1 : ℝ) ≤ Real.pi ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    have hexp : (1 : ℝ) ≤ Real.exp (α + 3 / 4) := Real.one_le_exp (by linarith)
    have hD_ge : (N : ℝ) ^ (α + 1 / 2) ≤
        Real.pi ^ (3 / 4 : ℝ) * (N : ℝ) ^ (α + 1 / 2) * Real.exp (α + 3 / 4) := by
      calc (N : ℝ) ^ (α + 1 / 2) = 1 * (N : ℝ) ^ (α + 1 / 2) * 1 := by ring
        _ ≤ Real.pi ^ (3 / 4 : ℝ) * (N : ℝ) ^ (α + 1 / 2) * Real.exp (α + 3 / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpi (by positivity)) hexp zero_le_one
            (by positivity)
    exact hpow.trans (mul_le_mul_of_nonneg_left hD_ge (by positivity))

private lemma DConst_pow_m_ge_nat_add_one {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) {α : ℝ}
    (hα : -(1 / 2 : ℝ) ≤ α) {e : ℝ} (he_le : e ≤ (m : ℝ) * (α + 1 / 2)) :
    ((N : ℝ) + 1) ^ e ≤ 2 ^ ((m : ℝ) * (α + 1 / 2)) * (DConst N α) ^ m := by
  have hN1 : 1 ≤ N := hm.trans hmN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h1 : ((N : ℝ) + 1) ^ e ≤ ((N : ℝ) + 1) ^ ((m : ℝ) * (α + 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 he_le
  have h2 : ((N : ℝ) + 1) ^ ((m : ℝ) * (α + 1 / 2)) =
      (((N : ℝ) + 1) ^ (α + 1 / 2)) ^ m := by
    rw [mul_comm (m : ℝ) (α + 1 / 2), Real.rpow_mul (by positivity), Real.rpow_natCast]
  have h3 : (((N : ℝ) + 1) ^ (α + 1 / 2)) ^ m ≤ (2 ^ (α + 1 / 2) * DConst N α) ^ m :=
    pow_le_pow_left₀ (by positivity) (nat_add_one_rpow_le_DConst hN1 hα) m
  have h4 : (2 ^ (α + 1 / 2) * DConst N α) ^ m =
      2 ^ ((m : ℝ) * (α + 1 / 2)) * (DConst N α) ^ m := by
    rw [mul_pow, ← Real.rpow_natCast (2 ^ (α + 1 / 2)) m, ← Real.rpow_mul zero_le_two,
      mul_comm (α + 1 / 2) (m : ℝ)]
  exact h1.trans (h2 ▸ (h3.trans_eq h4))

private lemma DConst_tail_factor_dom {d m N : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) (hmN : m ≤ N)
    {α r : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hmr : (m : ℝ) + 1 < r)
    {p : ℝ} (hp_le : p ≤ (m : ℝ) * (α + 1 / 2) - (r - m)) :
    ((N : ℝ) + 1) ^ p ≤
      (2 ^ (d * (α + 1 / 2)) * r) *
        ((DConst N α) ^ m * (m : ℝ) / (r - m) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
          ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr_pos : 0 < r := by linarith
  have hrm_pos : 0 < r - m := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have ha12 : 0 ≤ α + 1 / 2 := by linarith
  have hD0_nn : 0 ≤ DConst N α := zero_le_one.trans (one_le_DConst hα (Or.inl (hm.trans hmN)))
  have hD_nn : 0 ≤ (DConst N α) ^ m := pow_nonneg hD0_nn m
  have h1 : ((N : ℝ) + 1) ^ p ≤ ((N : ℝ) + 1) ^ ((m : ℝ) * (α + 1 / 2) - (r - m)) :=
    Real.rpow_le_rpow_of_exponent_le hN1_ge1 hp_le
  have hsplit : ((N : ℝ) + 1) ^ ((m : ℝ) * (α + 1 / 2) - (r - m)) =
      ((N : ℝ) + 1) ^ ((m : ℝ) * (α + 1 / 2)) * ((N : ℝ) + 1) ^ (-(r - m)) := by
    rw [sub_eq_add_neg, Real.rpow_add hN1_pos]
  have hD_pow : ((N : ℝ) + 1) ^ ((m : ℝ) * (α + 1 / 2)) ≤
      2 ^ (d * (α + 1 / 2)) * (DConst N α) ^ m := by
    have h0 := DConst_pow_m_ge_nat_add_one hm hmN hα (e := (m : ℝ) * (α + 1 / 2)) le_rfl
    have hmd_r : (m : ℝ) ≤ d := by exact_mod_cast hmd
    have h2 : (2 : ℝ) ^ ((m : ℝ) * (α + 1 / 2)) ≤ (2 : ℝ) ^ (d * (α + 1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hmd_r ha12)
    exact h0.trans (mul_le_mul_of_nonneg_right h2 hD_nn)
  have hneg_pow : ((N : ℝ) + 1) ^ (-(r - m)) ≤ ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) := by
    have hbase : ((N : ℝ) + 1)⁻¹ ≤ (m : ℝ) / ((N : ℝ) + 1) := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hm_ge1 hN1_pos.le
    rw [Real.rpow_neg hN1_pos.le, ← Real.inv_rpow hN1_pos.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hN1_pos.le) hbase hrm_pos.le
  have hcoef_ge1 : 1 ≤ r * ((m : ℝ) / (r - m)) * (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d := by
    have hrm_coef : 1 ≤ r * ((m : ℝ) / (r - m)) := by
      rw [← mul_div_assoc, one_le_div hrm_pos]
      have : 0 ≤ r * (m - 1) := mul_nonneg hr_pos.le (by linarith)
      nlinarith
    have h2pow : (1 : ℝ) ≤ (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d :=
      one_le_pow₀ (by linarith [div_nonneg (Nat.cast_nonneg m) hN1_pos.le])
    exact one_le_mul_of_one_le_of_one_le hrm_coef h2pow
  calc ((N : ℝ) + 1) ^ p
      ≤ ((N : ℝ) + 1) ^ ((m : ℝ) * (α + 1 / 2)) * ((N : ℝ) + 1) ^ (-(r - m)) :=
        h1.trans_eq hsplit
    _ ≤ (2 ^ (d * (α + 1 / 2)) * (DConst N α) ^ m) * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m) :=
        mul_le_mul hD_pow hneg_pow (by positivity) (by positivity)
    _ = 1 * ((2 ^ (d * (α + 1 / 2)) * (DConst N α) ^ m) *
          ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := (one_mul _).symm
    _ ≤ (r * ((m : ℝ) / (r - m)) * (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d) *
          ((2 ^ (d * (α + 1 / 2)) * (DConst N α) ^ m) *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) :=
        mul_le_mul_of_nonneg_right hcoef_ge1 (by positivity)
    _ = (2 ^ (d * (α + 1 / 2)) * r) *
          ((DConst N α) ^ m * (m : ℝ) / (r - m) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by ring

private lemma one_le_DConst_tail_factor {d m N : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) (hmN : m ≤ N)
    {α r : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hmr : (m : ℝ) + 1 < r)
    (hbeta : -(1 : ℝ) ≤ α + 1 / 2 - r) :
    1 ≤ (2 ^ (d * (α + 1 / 2)) * r) *
      ((DConst N α) ^ m * (m : ℝ) / (r - m) *
        (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
        ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha12 : 0 ≤ α + 1 / 2 := by linarith
  have hp_le : (0 : ℝ) ≤ (m : ℝ) * (α + 1 / 2) - (r - m) := by
    have h1 : r - m ≤ r - 1 := by linarith
    have h2 : r - 1 ≤ α + 1 / 2 := by linarith
    have h3 : α + 1 / 2 ≤ (m : ℝ) * (α + 1 / 2) := le_mul_of_one_le_left ha12 hm_ge1
    linarith
  simpa only [Real.rpow_zero] using DConst_tail_factor_dom hm hmd hmN hα hmr hp_le

end EnvelopeAndDConst

/-! ### 2. Tail Series, Torus Embedding, and Three-Regime `L^∞` Bounds -/

section ThreeRegimeBounds

private lemma summable_pi_prod_fin_nat :
    ∀ {d : ℕ} (g : Fin d → ℕ → ℝ), (∀ j n, 0 ≤ g j n) → (∀ j, Summable (g j)) →
      Summable (fun k : Fin d → ℕ ↦ ∏ j : Fin d, g j (k j)) ∧
        ∑' k : Fin d → ℕ, ∏ j : Fin d, g j (k j) = ∏ j : Fin d, ∑' n : ℕ, g j n
  | 0, _, _, _ => ⟨Summable.of_finite, by simp⟩
  | n + 1, g, hg_nn, hg_sum => by
      obtain ⟨ih_sum, ih_eq⟩ := summable_pi_prod_fin_nat (fun i : Fin n ↦ g i.succ)
        (fun i z ↦ hg_nn i.succ z) (fun i ↦ hg_sum i.succ)
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
      have hpair : Summable (fun q : ℕ × (Fin n → ℕ) ↦ g 0 q.1 * ∏ i : Fin n, g i.succ (q.2 i)) :=
        (hg_sum 0).mul_of_nonneg ih_sum (hg_nn 0)
          (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i.succ _)
      have hcomp : ((fun k : Fin (n + 1) → ℕ ↦ ∏ j, g j (k j)) ∘ ⇑e) =
          fun q : ℕ × (Fin n → ℕ) ↦ g 0 q.1 * ∏ i : Fin n, g i.succ (q.2 i) := by
        ext q; rw [Function.comp_apply, Fin.prod_univ_succ]; simp [e, Fin.consEquiv_apply]
      have hsum_pi : Summable (fun k : Fin (n + 1) → ℕ ↦ ∏ j, g j (k j)) := by
        rw [← e.summable_iff, hcomp]; exact hpair
      refine ⟨hsum_pi, ?_⟩
      rw [← e.tsum_eq, show (fun q ↦ ∏ j, g j (e q j)) = _ from hcomp,
        ← (hg_sum 0).tsum_mul_tsum ih_sum hpair, ih_eq, Fin.prod_univ_succ]

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith

private lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha2 : Summable (fun i ↦ a i ^ 2)) (hb2 : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ a i * b i) ∧
      ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hsum : Summable (fun i ↦ a i * b i) :=
    ((ha2.add hb2).div_const 2).of_nonneg_of_le (fun i ↦ mul_nonneg (ha_nn i) (hb_nn i))
      fun i ↦ by nlinarith [sq_nonneg (a i - b i)]
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun s ↦ ?_⟩
  have hmul : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans (mul_le_mul
      (ha2.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (hb2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hnn : 0 ≤ ∑ i ∈ s, a i * b i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (hb_nn i)
  exact ((Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hmul)).trans_eq
    (Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _)

private lemma norm_torus_eval_le_sobolevNorm {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
      MemWeightedSobolev d (s + (d : ℝ) / 2) f → ∀ z : UnitAddTorus (Fin d),
        ‖f z‖ ≤ C * sobolevNorm d (s + (d : ℝ) / 2) f := by
  let r : ℝ := s + (d : ℝ) / 2
  have ha : 1 < 2 * r := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [r]; linarith
  have hw_inv : Summable (fun p : Fin d → ℤ ↦ (sobolevWeight d r p)⁻¹ ^ 2) := by
    have h := summable_inv_sobolevWeight_sq (d := d) ha
    rwa [show 2 * r / 2 = r by ring] at h
  have hw_pos : 0 < ∑' p : Fin d → ℤ, (sobolevWeight d r p)⁻¹ ^ 2 := by
    have h0 : (0 : ℝ) < (sobolevWeight d r 0)⁻¹ ^ 2 :=
      pow_pos (inv_pos.mpr (sobolevWeight_pos d r 0)) 2
    exact lt_of_lt_of_le h0 (hw_inv.le_tsum 0 fun _ _ ↦ sq_nonneg _)
  refine ⟨Real.sqrt (∑' p : Fin d → ℤ, (sobolevWeight d r p)⁻¹ ^ 2),
    Real.sqrt_pos.mpr hw_pos, fun f hf_cont hf_sob z ↦ ?_⟩
  have hf_sum := summable_norm_torusFourierCoeff_of_memWeightedSobolev hd hs hf_sob
  have has := hasSum_torusFourier_of_memWeightedSobolev hd hs hf_cont hf_sob z
  have hnorm_sum : Summable (fun p : Fin d → ℤ ↦
      ‖torusFourierCoeff f p * UnitAddTorus.mFourier p z‖) := by
    refine hf_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((UnitAddTorus.mFourier p).norm_coe_le_norm z).trans_eq UnitAddTorus.mFourier_norm)
  have hfz_le : ‖f z‖ ≤ ∑' p : Fin d → ℤ, ‖torusFourierCoeff f p‖ := by
    rw [← has.tsum_eq]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun p ↦ ?_) hf_sum)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((UnitAddTorus.mFourier p).norm_coe_le_norm z).trans_eq UnitAddTorus.mFourier_norm)
  have hf_sq : Summable (fun p : Fin d → ℤ ↦ (sobolevWeight d r p * ‖torusFourierCoeff f p‖) ^ 2) :=
    ((memWeightedSobolev_iff d r f).mp hf_sob).congr fun p ↦ by ring
  have hcs := tsum_mul_le_sqrt_mul_sqrt
    (fun p ↦ inv_nonneg.mpr (sobolevWeight_pos d r p).le)
    (fun p ↦ mul_nonneg (sobolevWeight_pos d r p).le (norm_nonneg _))
    hw_inv hf_sq
  have heq_a : (∑' p : Fin d → ℤ,
      (sobolevWeight d r p)⁻¹ * (sobolevWeight d r p * ‖torusFourierCoeff f p‖)) =
      ∑' p : Fin d → ℤ, ‖torusFourierCoeff f p‖ := tsum_congr fun p ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (sobolevWeight_pos d r p).ne', one_mul]
  have heq_b : Real.sqrt (∑' p : Fin d → ℤ,
      (sobolevWeight d r p * ‖torusFourierCoeff f p‖) ^ 2) = sobolevNorm d r f := by
    rw [sobolevNorm_def, sobolevNormSq_def]
    congr 1; exact tsum_congr fun p ↦ by ring
  exact hfz_le.trans (heq_a ▸ (hcs.2.trans_eq (by rw [heq_b])))

private lemma sum_rpow_beta_tail_le {d m N : ℕ} (_hm : 1 ≤ m) (_hmd : m ≤ d) (hmN : m ≤ N)
    {β : ℝ} (hβ : β < -1) :
    Summable (fun k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧
        (Function.coeffSupp k).card ≤ m} ↦ ∏ j : Fin d, (1 + (k.1 j : ℝ)) ^ β) ∧
      ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧ (Function.coeffSupp k).card ≤ m},
          ∏ j : Fin d, (1 + (k.1 j : ℝ)) ^ β ≤
        (2 ^ d * (d : ℝ) * (∑' n : ℕ, (1 + (n : ℝ)) ^ β) ^ d *
          (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1))) * ((N : ℝ) + 1) ^ (β + 1) := by
  classical
  have hq : 1 < -β := by linarith
  have hbm_pos : 0 < -β - 1 := by linarith
  have hcoef_nn : 0 ≤ 1 + (-β - 1)⁻¹ := by positivity
  have h1d := tsum_rpow_neg_shift_le (q := -β) hq (L := 1) le_rfl
  have hsum_1d : Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ β) := by
    refine h1d.1.congr fun n ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, neg_neg]
  let S1 : ℝ := ∑' n : ℕ, (1 + (n : ℝ)) ^ β
  have hS1_ge1 : 1 ≤ S1 := by
    simpa [S1] using hsum_1d.le_tsum 0 fun _ _ ↦ by positivity
  let Um : Finset (Finset (Fin d)) := Finset.univ.filter fun u ↦ 1 ≤ u.card ∧ u.card ≤ m
  let L0 : ℕ → ℕ := fun j ↦ (N + j) / j
  have hL0_pos : ∀ j : ℕ, 1 ≤ j → j ≤ m → 1 ≤ L0 j := fun j hj hjm ↦ by
    dsimp [L0]
    have hjN : j ≤ N := hjm.trans hmN
    exact Nat.div_pos (by omega) hj
  have hL0_real : ∀ j : ℕ, 1 ≤ j → ((N : ℝ) + 1) / (j : ℝ) ≤ (L0 j : ℝ) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    rw [div_le_iff₀ hj_pos]
    have hdiv := Nat.lt_div_mul_add (a := N + j) (b := j) (by omega)
    have hnat : N + 1 ≤ (N + j) / j * j := by nlinarith
    exact_mod_cast hnat
  let B : ℝ := (2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1))) *
    ((N : ℝ) + 1) ^ (β + 1)
  have hfin : ∀ S : Finset {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧
      (Function.coeffSupp k).card ≤ m},
      ∑ k ∈ S, (∏ j : Fin d, (1 + (k.1 j : ℝ)) ^ β) ≤ B := by
    intro S
    let S₀ : Finset (Fin d → ℕ) := S.image Subtype.val
    have hS_eq : ∑ k ∈ S, (∏ j : Fin d, (1 + (k.1 j : ℝ)) ^ β) =
        ∑ k ∈ S₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β := by
      dsimp [S₀]; rw [Finset.sum_image]
      intro a _ b _ h; exact Subtype.ext h
    let Kmax : ℕ := S₀.sup kInfNorm
    let box : Finset (Fin d) → Fin d → Finset (Fin d → ℕ) := fun u i₀ ↦
      Fintype.piFinset fun j : Fin d ↦
        if j = i₀ then Finset.Icc (L0 u.card) Kmax
        else if j ∈ u then Finset.range (Kmax + 1)
        else {0}
    have hcov : S₀ ⊆ Um.biUnion fun u ↦ u.biUnion fun i₀ ↦ box u i₀ := by
      intro k hk
      obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hk
      have hk_not := k'.2.1
      have hk_card := k'.2.2
      rw [mem_KNmdFinset_iff] at hk_not
      have hk_sum : N + 1 ≤ ∑ i : Fin d, k'.1 i := by
        by_contra hlt; exact hk_not ⟨hk_card, by omega⟩
      have hk_supp_ne : (Function.coeffSupp k'.1).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Function.coeffSupp_eq_empty_iff] at hne
        have h0 : ∑ i : Fin d, k'.1 i = 0 := by simp [hne]
        omega
      let u := Function.coeffSupp k'.1
      have hu_mem : u ∈ Um := by
        simp only [Um, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.card_pos.mpr hk_supp_ne, hk_card⟩
      have hu_ge1 : 1 ≤ u.card := Finset.card_pos.mpr hk_supp_ne
      have hL1 : 1 ≤ L0 u.card := hL0_pos u.card hu_ge1 hk_card
      have hex_i₀ : ∃ i₀ ∈ u, L0 u.card ≤ k'.1 i₀ := by
        by_contra hall; push Not at hall
        have hsum_u : ∑ i : Fin d, k'.1 i = ∑ i ∈ u, k'.1 i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          by_contra hne
          exact hi ((Function.mem_coeffSupp_iff k'.1 i).mpr hne)
        have hlt_u : ∑ i ∈ u, (k'.1 i + 1) ≤ ∑ _i ∈ u, L0 u.card :=
          Finset.sum_le_sum fun i hi ↦ hall i hi
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hlt_u
        have hmul_le : u.card * L0 u.card ≤ N + u.card := by
          dsimp [L0]; exact Nat.mul_div_le (N + u.card) u.card
        omega
      obtain ⟨i₀, hi₀_u, hi₀_ge⟩ := hex_i₀
      rw [Finset.mem_biUnion]
      refine ⟨u, hu_mem, Finset.mem_biUnion.mpr ⟨i₀, hi₀_u, ?_⟩⟩
      simp only [box, Fintype.mem_piFinset]
      intro j
      have hjk : k'.1 j ≤ Kmax := (apply_le_kInfNorm k'.1 j).trans (Finset.le_sup hk)
      by_cases hji : j = i₀
      · simp only [hji, ↓reduceIte, Finset.mem_Icc, hi₀_ge, true_and]
        simpa [hji] using hjk
      · by_cases hju : j ∈ u
        · simp [hji, hju, Finset.mem_range, Nat.lt_succ_of_le hjk]
        · have hj0 : k'.1 j = 0 := by
            by_contra hne; exact hju ((Function.mem_coeffSupp_iff k'.1 j).mpr hne)
          simp [hji, hju, hj0]
    have hsum1 : ∑ k ∈ S₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β ≤
        ∑ u ∈ Um, ∑ i₀ ∈ u, ∑ k ∈ box u i₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β := by
      calc ∑ k ∈ S₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β
          ≤ ∑ k ∈ Um.biUnion (fun u ↦ u.biUnion fun i₀ ↦ box u i₀),
              ∏ j : Fin d, (1 + (k j : ℝ)) ^ β :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
        _ ≤ ∑ u ∈ Um, ∑ k ∈ u.biUnion (fun i₀ ↦ box u i₀),
              ∏ j : Fin d, (1 + (k j : ℝ)) ^ β :=
            sum_biUnion_le_sum Um _ fun _ ↦ by positivity
        _ ≤ ∑ u ∈ Um, ∑ i₀ ∈ u, ∑ k ∈ box u i₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β :=
            Finset.sum_le_sum fun u _ ↦ sum_biUnion_le_sum u (box u) fun _ ↦ by positivity
    have hbox_le : ∀ u ∈ Um, ∀ i₀ ∈ u,
        ∑ k ∈ box u i₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β ≤
          S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)) * ((N : ℝ) + 1) ^ (β + 1) := by
      intro u hu i₀ _
      simp only [Um, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hL1 := hL0_pos u.card hu.1 hu.2
      have hL_tail := tsum_rpow_neg_shift_le (q := -β) hq hL1
      have hbox_eq : ∑ k ∈ box u i₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β =
          ∏ j : Fin d, ∑ l ∈ (if j = i₀ then Finset.Icc (L0 u.card) Kmax
            else if j ∈ u then Finset.range (Kmax + 1) else {0}), (1 + (l : ℝ)) ^ β := by
        symm; exact Finset.prod_univ_sum _ fun (_ : Fin d) (l : ℕ) ↦ (1 + (l : ℝ)) ^ β
      rw [hbox_eq]
      have hj_le : ∀ j : Fin d, j ≠ i₀ →
          ∑ l ∈ (if j = i₀ then Finset.Icc (L0 u.card) Kmax
            else if j ∈ u then Finset.range (Kmax + 1) else {0}), (1 + (l : ℝ)) ^ β ≤ S1 := by
        intro j hji
        by_cases hju : j ∈ u
        · simp only [hji, ↓reduceIte, hju]
          exact hsum_1d.sum_le_tsum _ fun _ _ ↦ by positivity
        · simp only [hji, ↓reduceIte, hju, Finset.sum_singleton, Nat.cast_zero, add_zero,
            Real.one_rpow]
          exact hS1_ge1
      have hi0_le :
          ∑ l ∈ (if i₀ = i₀ then Finset.Icc (L0 u.card) Kmax
            else if i₀ ∈ u then Finset.range (Kmax + 1) else {0}), (1 + (l : ℝ)) ^ β ≤
            (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)) * ((N : ℝ) + 1) ^ (β + 1) := by
        simp only [↓reduceIte]
        let K : Finset ℕ := (Finset.Icc (L0 u.card) Kmax).image fun l ↦ l - L0 u.card
        have hsum_Icc : ∑ l ∈ Finset.Icc (L0 u.card) Kmax, (1 + (l : ℝ)) ^ β ≤
            ∑' n : ℕ, ((L0 u.card + n : ℕ) : ℝ) ^ (-(-β)) := by
          have h1 : ∑ l ∈ Finset.Icc (L0 u.card) Kmax, (1 + (l : ℝ)) ^ β ≤
              ∑ l ∈ Finset.Icc (L0 u.card) Kmax, (l : ℝ) ^ (-(-β)) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hl1 : 1 ≤ l := hL1.trans (Finset.mem_Icc.mp hl).1
            have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
            rw [neg_neg]
            exact Real.rpow_le_rpow_of_nonpos hl_pos (by linarith) (by linarith)
          have h2 : ∑ l ∈ Finset.Icc (L0 u.card) Kmax, (l : ℝ) ^ (-(-β)) =
              ∑ n ∈ K, ((L0 u.card + n : ℕ) : ℝ) ^ (-(-β)) := by
            dsimp [K]; rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun l hl ↦ ?_
              rw [Nat.add_sub_cancel' (Finset.mem_Icc.mp hl).1]
            · intro a ha b hb hab
              dsimp only at hab
              have ha1 := (Finset.mem_Icc.mp ha).1
              have hb1 := (Finset.mem_Icc.mp hb).1
              omega
          exact h1.trans (h2 ▸ hL_tail.1.sum_le_tsum K fun _ _ ↦ by positivity)
        have hL_ge1 : (1 : ℝ) ≤ (L0 u.card : ℝ) := by exact_mod_cast hL1
        have hL_pow1 : (L0 u.card : ℝ) ^ (-(-β)) ≤ (L0 u.card : ℝ) ^ (-(-β - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
        have hL_eq : (L0 u.card : ℝ) ^ (-(-β - 1)) = (L0 u.card : ℝ) ^ (β + 1) := by
          congr 1; ring
        have htail_bd : ∑' n : ℕ, ((L0 u.card + n : ℕ) : ℝ) ^ (-(-β)) ≤
            (1 + (-β - 1)⁻¹) * (L0 u.card : ℝ) ^ (β + 1) := by
          calc ∑' n : ℕ, ((L0 u.card + n : ℕ) : ℝ) ^ (-(-β))
              ≤ (L0 u.card : ℝ) ^ (-(-β)) +
                  (L0 u.card : ℝ) ^ (-(-β - 1)) / (-β - 1) := hL_tail.2
            _ ≤ (L0 u.card : ℝ) ^ (β + 1) + (L0 u.card : ℝ) ^ (β + 1) / (-β - 1) := by
                rw [← hL_eq]; gcongr
            _ = (1 + (-β - 1)⁻¹) * (L0 u.card : ℝ) ^ (β + 1) := by
                rw [div_eq_mul_inv]; ring
        have hu_pos : (0 : ℝ) < (u.card : ℝ) := by exact_mod_cast hu.1
        have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hL_pow2 :
            (L0 u.card : ℝ) ^ (β + 1) ≤ (d : ℝ) ^ (-(β + 1)) * ((N : ℝ) + 1) ^ (β + 1) := by
          have hr1 : (L0 u.card : ℝ) ^ (β + 1) ≤ (((N : ℝ) + 1) / (u.card : ℝ)) ^ (β + 1) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hN1_pos hu_pos) (hL0_real u.card hu.1)
              (by linarith)
          have hdiv_eq : (((N : ℝ) + 1) / (u.card : ℝ)) ^ (β + 1) =
              (u.card : ℝ) ^ (-(β + 1)) * ((N : ℝ) + 1) ^ (β + 1) := by
            rw [Real.div_rpow hN1_pos.le hu_pos.le, Real.rpow_neg hu_pos.le, div_eq_mul_inv,
              mul_comm]
          have hu_le_d : (u.card : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast (Finset.card_le_univ u).trans (by simp [Fintype.card_fin])
          have hpow_d : (u.card : ℝ) ^ (-(β + 1)) ≤ (d : ℝ) ^ (-(β + 1)) :=
            Real.rpow_le_rpow hu_pos.le hu_le_d (by linarith)
          exact hr1.trans (hdiv_eq ▸ mul_le_mul_of_nonneg_right hpow_d (by positivity))
        exact hsum_Icc.trans (htail_bd.trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hL_pow2 hcoef_nn))
      have herase : ∏ j ∈ Finset.univ.erase i₀,
          ∑ l ∈ (if j = i₀ then Finset.Icc (L0 u.card) Kmax
            else if j ∈ u then Finset.range (Kmax + 1) else {0}), (1 + (l : ℝ)) ^ β ≤ S1 ^ d := by
        have h1 : ∏ j ∈ Finset.univ.erase i₀,
            ∑ l ∈ (if j = i₀ then Finset.Icc (L0 u.card) Kmax
              else if j ∈ u then Finset.range (Kmax + 1) else {0}), (1 + (l : ℝ)) ^ β ≤
            ∏ _j ∈ Finset.univ.erase i₀, S1 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            fun j hj ↦ hj_le j (Finset.mem_erase.mp hj).1
        refine h1.trans ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_right₀ hS1_ge1 (Nat.sub_le d 1)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      calc (∑ l ∈ (if i₀ = i₀ then Finset.Icc (L0 u.card) Kmax
              else if i₀ ∈ u then Finset.range (Kmax + 1) else {0}), (1 + (l : ℝ)) ^ β) *
            ∏ j ∈ Finset.univ.erase i₀,
              ∑ l ∈ (if j = i₀ then Finset.Icc (L0 u.card) Kmax
                else if j ∈ u then Finset.range (Kmax + 1) else {0}), (1 + (l : ℝ)) ^ β
          ≤ ((1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)) * ((N : ℝ) + 1) ^ (β + 1)) * S1 ^ d :=
            mul_le_mul hi0_le herase
              (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)) * ((N : ℝ) + 1) ^ (β + 1) := by
            ring
    have hinner : ∀ u ∈ Um,
        ∑ i₀ ∈ u, ∑ k ∈ box u i₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β ≤
          (d : ℝ) * (S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)) *
            ((N : ℝ) + 1) ^ (β + 1)) := by
      intro u hu
      have hsum_i₀ := Finset.sum_le_sum fun i₀ hi₀ ↦ hbox_le u hu i₀ hi₀
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_i₀
      have hud : (u.card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Finset.card_le_univ u).trans (by simp [Fintype.card_fin])
      have hterm_nn : 0 ≤ S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)) *
          ((N : ℝ) + 1) ^ (β + 1) := by positivity
      exact hsum_i₀.trans (mul_le_mul_of_nonneg_right hud hterm_nn)
    have hUm_card : (Um.card : ℝ) ≤ (2 : ℝ) ^ d := by
      have hc := Finset.card_filter_le (Finset.univ : Finset (Finset (Fin d)))
        (fun u ↦ 1 ≤ u.card ∧ u.card ≤ m)
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hc
      exact_mod_cast hc
    have htot := hsum1.trans (Finset.sum_le_sum hinner)
    rw [Finset.sum_const, nsmul_eq_mul] at htot
    have hd_term_nn : 0 ≤ (d : ℝ) * (S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)) *
        ((N : ℝ) + 1) ^ (β + 1)) := by positivity
    calc ∑ k ∈ S, ∏ j : Fin d, (1 + (k.1 j : ℝ)) ^ β
        = ∑ k ∈ S₀, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β := hS_eq
      _ ≤ (Um.card : ℝ) * ((d : ℝ) * (S1 ^ d * (1 + (-β - 1)⁻¹) *
            (d : ℝ) ^ (-(β + 1)) * ((N : ℝ) + 1) ^ (β + 1))) := htot
      _ ≤ (2 : ℝ) ^ d * ((d : ℝ) * (S1 ^ d * (1 + (-β - 1)⁻¹) *
            (d : ℝ) ^ (-(β + 1)) * ((N : ℝ) + 1) ^ (β + 1))) :=
          mul_le_mul_of_nonneg_right hUm_card hd_term_nn
      _ = B := by dsimp [B, S1]; ring
  exact ⟨summable_of_sum_le (fun _ ↦ by positivity) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin⟩

private lemma sum_one_add_rpow_range_le {β : ℝ} (hβ : -1 < β) (N : ℕ) :
    ∑ l ∈ Finset.range (N + 1), (1 + (l : ℝ)) ^ β ≤
      (1 + (β + 1)⁻¹) * ((N : ℝ) + 1) ^ (β + 1) := by
  have hb1 : 0 < β + 1 := by linarith
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN1_pow : 1 ≤ ((N : ℝ) + 1) ^ (β + 1) := Real.one_le_rpow hN1_ge1 hb1.le
  rcases le_or_gt 0 β with hβ0 | hβ_neg
  · have hterm : ∀ l ∈ Finset.range (N + 1), (1 + (l : ℝ)) ^ β ≤ ((N : ℝ) + 1) ^ β := by
      intro l hl
      have hl_le : (l : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact Real.rpow_le_rpow (by positivity) (by linarith) hβ0
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
    have hmul : ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ β = ((N : ℝ) + 1) ^ (β + 1) := by
      calc ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ β
          = ((N : ℝ) + 1) ^ (1 : ℝ) * ((N : ℝ) + 1) ^ β := by rw [Real.rpow_one]
        _ = ((N : ℝ) + 1) ^ (1 + β) :=
            (Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ) + 1) _ _).symm
        _ = ((N : ℝ) + 1) ^ (β + 1) := by rw [add_comm 1 β]
    have hcoef : (1 : ℝ) ≤ 1 + (β + 1)⁻¹ := by linarith [inv_pos.mpr hb1]
    exact hsum.trans (hmul ▸ le_mul_of_one_le_left (by positivity) hcoef)
  · rw [Finset.sum_range_succ']
    let F : ℝ → ℝ := fun t ↦ t ^ (β + 1) / (β + 1)
    have hstep : ∀ l : ℕ, (1 + ((l + 1 : ℕ) : ℝ)) ^ β ≤ F ((l + 2 : ℝ)) - F ((l + 1 : ℝ)) := by
      intro l
      have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hl_lt : (l : ℝ) + 1 < (l : ℝ) + 2 := by linarith
      have hcont : ContinuousOn F (Set.Icc ((l : ℝ) + 1) ((l : ℝ) + 2)) := by
        refine ContinuousOn.div_const ?_ _
        exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp; linarith [ht.1])
      have hderiv : ∀ t ∈ Set.Ioo ((l : ℝ) + 1) ((l : ℝ) + 2), HasDerivAt F (t ^ β) t := by
        intro t ht
        have ht_pos : 0 < t := hl1_pos.trans ht.1
        have hd0 : HasDerivAt (fun x : ℝ ↦ x ^ (β + 1)) ((β + 1) * t ^ (β + 1 - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
        have hd1 := hd0.div_const (β + 1)
        have heq : (β + 1) * t ^ (β + 1 - 1) / (β + 1) = t ^ β := by
          rw [show β + 1 - 1 = β by ring]; field_simp [hb1.ne']
        simpa only [F, heq] using hd1
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ t ^ β) hl_lt hcont hderiv
      have hden : ((l : ℝ) + 2) - ((l : ℝ) + 1) = 1 := by ring
      have hc_pos : 0 < c := hl1_pos.trans hc_mem.1
      have hcomp : ((l : ℝ) + 2) ^ β ≤ c ^ β :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le hβ_neg.le
      rw [hc_eq, hden, div_one] at hcomp
      simpa only [Nat.cast_add, Nat.cast_one,
        show (1 : ℝ) + ((l : ℝ) + 1) = (l : ℝ) + 2 by ring] using hcomp
    have htail : ∑ l ∈ Finset.range N, (1 + ((l + 1 : ℕ) : ℝ)) ^ β ≤
        ((N : ℝ) + 1) ^ (β + 1) / (β + 1) := by
      have h1 : ∑ l ∈ Finset.range N, (1 + ((l + 1 : ℕ) : ℝ)) ^ β ≤
          ∑ l ∈ Finset.range N, (F (((l + 1 : ℕ) : ℝ) + 1) - F ((l : ℝ) + 1)) :=
        Finset.sum_le_sum fun l _ ↦ by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hstep l
      have htel := Finset.sum_range_sub (fun l : ℕ ↦ F ((l : ℝ) + 1)) N
      have hF1 : 0 ≤ F ((0 : ℕ) + 1) := by dsimp [F]; positivity
      have heq_f : (∑ l ∈ Finset.range N, (F (((l + 1 : ℕ) : ℝ) + 1) - F ((l : ℝ) + 1))) =
          F ((N : ℝ) + 1) - F ((0 : ℕ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using htel
      rw [heq_f] at h1
      have hFN : F ((N : ℝ) + 1) = ((N : ℝ) + 1) ^ (β + 1) / (β + 1) := rfl
      linarith
    have h0 : (1 + ((0 : ℕ) : ℝ)) ^ β = 1 := by simp
    rw [h0]
    calc (∑ l ∈ Finset.range N, (1 + ((l + 1 : ℕ) : ℝ)) ^ β) + 1
        ≤ ((N : ℝ) + 1) ^ (β + 1) / (β + 1) + ((N : ℝ) + 1) ^ (β + 1) :=
          add_le_add htail hN1_pow
      _ = (1 + (β + 1)⁻¹) * ((N : ℝ) + 1) ^ (β + 1) := by rw [div_eq_mul_inv]; ring

private lemma sum_KNmdFinset_prod_rpow_le (d m N : ℕ) {β : ℝ} (hβ : -1 < β) :
    ∑ k ∈ KNmdFinset d N m, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β ≤
      (2 ^ d * (1 + (β + 1)⁻¹) ^ d) * ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1)) := by
  classical
  let Um0 : Finset (Finset (Fin d)) := Finset.univ.filter fun u ↦ u.card ≤ m
  let boxN : Finset (Fin d) → Finset (Fin d → ℕ) := fun u ↦
    Fintype.piFinset fun j : Fin d ↦ if j ∈ u then Finset.range (N + 1) else {0}
  have hcov : KNmdFinset d N m ⊆ Um0.biUnion boxN := by
    intro k hk
    rw [mem_KNmdFinset_iff] at hk
    rw [Finset.mem_biUnion]
    refine ⟨Function.coeffSupp k, ?_, ?_⟩
    · simp only [Um0, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk.1
    · simp only [boxN, Fintype.mem_piFinset]
      intro j
      by_cases hju : j ∈ Function.coeffSupp k
      · simp only [hju, ↓reduceIte, Finset.mem_range]
        exact Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hk.2)
      · have hj0 : k j = 0 := by
          by_contra hne; exact hju ((Function.mem_coeffSupp_iff k j).mpr hne)
        simp [hju, hj0]
  have hsum1 : ∑ k ∈ KNmdFinset d N m, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β ≤
      ∑ u ∈ Um0, ∑ k ∈ boxN u, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans
      (sum_biUnion_le_sum Um0 boxN fun _ ↦ by positivity)
  have hb1_pos : 0 < β + 1 := by linarith
  have hK_ge1 : (1 : ℝ) ≤ 1 + (β + 1)⁻¹ := by linarith [inv_pos.mpr hb1_pos]
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN1_pow : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (β + 1) :=
    Real.one_le_rpow hN1_ge1 (by linarith)
  have hbox_le : ∀ u ∈ Um0, ∑ k ∈ boxN u, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β ≤
      (1 + (β + 1)⁻¹) ^ d * ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1)) := by
    intro u hu
    simp only [Um0, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hbox_eq : ∑ k ∈ boxN u, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β =
        ∏ j : Fin d, ∑ l ∈ (if j ∈ u then Finset.range (N + 1) else {0}), (1 + (l : ℝ)) ^ β := by
      symm; exact Finset.prod_univ_sum _ fun (_ : Fin d) (l : ℕ) ↦ (1 + (l : ℝ)) ^ β
    rw [hbox_eq, ← Finset.prod_mul_prod_compl u]
    have hcompl : ∏ j ∈ uᶜ, ∑ l ∈ (if j ∈ u then Finset.range (N + 1) else {0}),
        (1 + (l : ℝ)) ^ β = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [Finset.mem_compl.mp hj]
    have hu_prod : ∏ j ∈ u, ∑ l ∈ (if j ∈ u then Finset.range (N + 1) else {0}),
        (1 + (l : ℝ)) ^ β ≤
        ((1 + (β + 1)⁻¹) * ((N : ℝ) + 1) ^ (β + 1)) ^ u.card := by
      calc ∏ j ∈ u, ∑ l ∈ (if j ∈ u then Finset.range (N + 1) else {0}), (1 + (l : ℝ)) ^ β
          ≤ ∏ _j ∈ u, ((1 + (β + 1)⁻¹) * ((N : ℝ) + 1) ^ (β + 1)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
            intro j hj
            simp only [hj, ↓reduceIte]
            exact sum_one_add_rpow_range_le hβ N
        _ = ((1 + (β + 1)⁻¹) * ((N : ℝ) + 1) ^ (β + 1)) ^ u.card := Finset.prod_const _
    rw [hcompl, mul_one]
    rw [mul_pow] at hu_prod
    have hK_pow : (1 + (β + 1)⁻¹) ^ u.card ≤ (1 + (β + 1)⁻¹) ^ d := by
      have hud : u.card ≤ d := (Finset.card_le_univ u).trans (by simp [Fintype.card_fin])
      exact pow_le_pow_right₀ hK_ge1 hud
    have hN_pow : (((N : ℝ) + 1) ^ (β + 1)) ^ u.card ≤ ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1)) := by
      calc (((N : ℝ) + 1) ^ (β + 1)) ^ u.card
          ≤ (((N : ℝ) + 1) ^ (β + 1)) ^ m := pow_le_pow_right₀ hN1_pow hu
        _ = ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1)) := by
          rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ (β + 1)) m,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1), mul_comm (β + 1) (m : ℝ)]
    exact hu_prod.trans (mul_le_mul hK_pow hN_pow (by positivity) (by positivity))
  have hUm0_card : (Um0.card : ℝ) ≤ (2 : ℝ) ^ d := by
    have hc := Finset.card_filter_le (Finset.univ : Finset (Finset (Fin d))) (fun u ↦ u.card ≤ m)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hc
    exact_mod_cast hc
  have htot := hsum1.trans (Finset.sum_le_sum hbox_le)
  rw [Finset.sum_const, nsmul_eq_mul] at htot
  have hrhs_nn : 0 ≤ (1 + (β + 1)⁻¹) ^ d * ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1)) := by positivity
  calc ∑ k ∈ KNmdFinset d N m, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β
      ≤ (Um0.card : ℝ) * ((1 + (β + 1)⁻¹) ^ d * ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1))) := htot
    _ ≤ (2 : ℝ) ^ d * ((1 + (β + 1)⁻¹) ^ d * ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1))) :=
        mul_le_mul_of_nonneg_right hUm0_card hrhs_nn
    _ = (2 ^ d * (1 + (β + 1)⁻¹) ^ d) * ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1)) := by ring

private lemma norm_sub_jacobiProj_le_case_lt {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s)
    (hbeta : α + 1 / 2 - (s + (d : ℝ) / 2) < -1) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f → MemWeightedWiener d s f →
        ∀ x : Fin d → ℝ, (∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) →
          ‖f (torusEmbed d x) - jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x‖ ≤
            C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * wienerWeightNorm d s f +
              ((torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) *
                (DConst N α) ^ m * (m : ℝ) / (s + (d : ℝ) / 2 - m)) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) := by
  let r : ℝ := s + (d : ℝ) / 2
  let β : ℝ := α + 1 / 2 - r
  have hr_half : 1 / 2 < r := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [r]; linarith
  have hα' : -1 < α := by linarith
  obtain ⟨C_jac, hC_jac_pos, hC_jac⟩ := norm_jacobiCoeff_le_prod_rpow d hα hr_half
  let E₁ : ℝ := pTildeEnvelopeConst α
  have hE₁_pos : 0 < E₁ := pTildeEnvelopeConst_pos hα
  let S1 : ℝ := ∑' n : ℕ, (1 + (n : ℝ)) ^ β
  have h1d := tsum_rpow_neg_shift_le (q := -β) (by dsimp [β, r] at hbeta ⊢; linarith)
    (L := 1) le_rfl
  have hsum_1d : Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ β) :=
    h1d.1.congr fun n ↦ by simp only [Nat.cast_add, Nat.cast_one, neg_neg]
  have hS1_ge1 : 1 ≤ S1 := by simpa [S1] using hsum_1d.le_tsum 0 fun _ _ ↦ by positivity
  let C_tr : ℝ := (1 + (4 : ℝ) ^ d) * 2 ^ ((d : ℝ) * ((d : ℝ) + 1) / 2)
  let C_tail : ℝ := 2 * C_jac * E₁ ^ d *
    (2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1))) *
    (2 ^ (d * (α + 1 / 2)) * r)
  have hC_tr_pos : 0 < C_tr := by positivity
  have hC_tail_pos : 0 < C_tail := by
    have hbm_pos : 0 < -β - 1 := by dsimp [β, r] at hbeta ⊢; linarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hr_pos : 0 < r := by dsimp [r]; positivity
    positivity
  let C : ℝ := max C_tr C_tail
  refine ⟨C, lt_of_lt_of_le hC_tr_pos (le_max_left _ _),
    fun m N hm hmd hmN hmr f hf_cont hf_sob hf_wien x hx ↦ ?_⟩
  have hf_sum := summable_norm_torusFourierCoeff_of_memWeightedSobolev hd hs hf_sob
  have hf_int : Integrable f volume := by
    let _ : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin d))) := inferInstance
    exact hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let f_e : (Fin d → ℝ) → ℂ := fun y ↦ f (torusEmbed d y)
  let Tm : UnitAddTorus (Fin d) → ℂ := torusAnovaTruncFun d m f
  let Tm_e : (Fin d → ℝ) → ℂ := fun y ↦ Tm (torusEmbed d y)
  let h_rem : (Fin d → ℝ) → ℂ := fun y ↦ f_e y - Tm_e y
  let M_tr : ℝ :=
    2 ^ ((d : ℝ) * ((d : ℝ) + 1) / 2) * 2 ^ (-r * ((m : ℝ) + 1)) * wienerWeightNorm d s f
  have hM_tr_nn : 0 ≤ M_tr := mul_nonneg (by positivity) (wienerWeightNorm_nonneg d s f)
  have hrem_bd : ∀ z : Fin d → ℝ, ‖h_rem z‖ ≤ M_tr := fun z ↦
    norm_sub_torusAnovaTruncFun_le_of_le hmd hs.le hf_cont hf_wien (torusEmbed d z)
  have hf_e_cont : Continuous f_e := hf_cont.comp (continuous_torusEmbed d)
  have hTm_cont : Continuous Tm := continuous_torusAnovaTruncFun hf_sum
  have hTm_e_cont : Continuous Tm_e := hTm_cont.comp (continuous_torusEmbed d)
  have hrem_cont : Continuous h_rem := hf_e_cont.sub hTm_e_cont
  let g_m : (Fin d → ℝ) → ℂ := moebiusProj d m α h_rem
  have hg_cont : Continuous g_m := continuous_moebiusProj d m hα' hrem_cont hrem_bd
  have hf_lp : MemLp f_e 2 (prodJacobiMeasure d α) := memLp_two_of_continuous hα' hf_e_cont
  have hTm_lp : MemLp Tm_e 2 (prodJacobiMeasure d α) := memLp_two_of_continuous hα' hTm_e_cont
  have hsplit_eq : f_e x - jacobiProj N m α f_e x =
      h_rem x - g_m x + (g_m x - jacobiProj N m α g_m x) + (Tm_e x - jacobiProj N m α Tm_e x) := by
    have hp1 : jacobiProj N m α g_m x = jacobiProj N m α h_rem x :=
      jacobiProj_moebiusProj d N m hα' hrem_cont hrem_bd x
    have hp2 : jacobiProj N m α h_rem x = jacobiProj N m α f_e x - jacobiProj N m α Tm_e x :=
      jacobiProj_sub hα' hf_lp hTm_lp x
    rw [hp1, hp2]; dsimp [h_rem]; ring
  have htri : ‖f_e x - jacobiProj N m α f_e x‖ ≤
      (‖h_rem x‖ + ‖g_m x‖) +
        (‖g_m x - jacobiProj N m α g_m x‖ + ‖Tm_e x - jacobiProj N m α Tm_e x‖) := by
    rw [hsplit_eq]
    calc ‖h_rem x - g_m x + (g_m x - jacobiProj N m α g_m x) +
            (Tm_e x - jacobiProj N m α Tm_e x)‖
        ≤ ‖h_rem x - g_m x + (g_m x - jacobiProj N m α g_m x)‖ +
            ‖Tm_e x - jacobiProj N m α Tm_e x‖ := norm_add_le _ _
      _ ≤ (‖h_rem x - g_m x‖ + ‖g_m x - jacobiProj N m α g_m x‖) +
            ‖Tm_e x - jacobiProj N m α Tm_e x‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖h_rem x‖ + ‖g_m x‖) + ‖g_m x - jacobiProj N m α g_m x‖) +
            ‖Tm_e x - jacobiProj N m α Tm_e x‖ := by gcongr; exact norm_sub_le _ _
      _ = (‖h_rem x‖ + ‖g_m x‖) +
            (‖g_m x - jacobiProj N m α g_m x‖ + ‖Tm_e x - jacobiProj N m α Tm_e x‖) := by ring
  have htr_part :
      ‖h_rem x‖ + ‖g_m x‖ ≤ C_tr * (2 ^ (-r * ((m : ℝ) + 1)) * wienerWeightNorm d s f) := by
    have h1 := hrem_bd x
    have h2 : ‖g_m x‖ ≤ (4 : ℝ) ^ d * M_tr :=
      norm_moebiusProj_le d m hα' hrem_cont hM_tr_nn (fun z _ ↦ hrem_bd z) hx
    calc ‖h_rem x‖ + ‖g_m x‖ ≤ M_tr + (4 : ℝ) ^ d * M_tr := add_le_add h1 h2
      _ = C_tr * (2 ^ (-r * ((m : ℝ) + 1)) * wienerWeightNorm d s f) := by
        dsimp [C_tr, M_tr]; ring
  have hpi_sum := summable_pi_prod_fin_nat (fun (_ : Fin d) (n : ℕ) ↦ (1 + (n : ℝ)) ^ β)
    (fun _ _ ↦ by positivity) (fun _ ↦ hsum_1d)
  let Bfn : (Fin d → ℕ) → ℝ := fun k ↦
    (C_jac * E₁ ^ d * sobolevNorm d r f) * ∏ j : Fin d, (1 + (k j : ℝ)) ^ β
  have hB_sum : Summable Bfn := hpi_sum.1.mul_left _
  have hrpow_id : ∀ (k : Fin d → ℕ),
      (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (α + 1 / 2)) =
        ∏ j : Fin d, (1 + (k j : ℝ)) ^ β := fun k ↦ by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (k j : ℝ))]
    congr 1; dsimp [β]; ring
  have hg_coeff_bd : ∀ k : Fin d → ℕ,
      ‖jacobiCoeff α g_m k‖ ≤
        if (Function.coeffSupp k).card ≤ m then
          C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f
        else 0 := fun k ↦ by
    rw [jacobiCoeff_moebiusProj d m hα' hrem_cont hrem_bd k]
    split_ifs with hkm
    · have hsub_sob :=
        memWeightedSobolev_sub_torusAnovaTruncFun (m := m) (r := r) hf_int hf_sum hf_sob
      have hsub_sn :=
        sobolevNorm_sub_torusAnovaTruncFun_le (m := m) (r := r) hf_int hf_sum hf_sob
      have hsub_c := hf_cont.sub hTm_cont
      have h1 := hC_jac (fun z ↦ f z - Tm z) hsub_c hsub_sob k
      calc ‖jacobiCoeff α h_rem k‖
          ≤ C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) *
              sobolevNorm d r (fun z ↦ f z - Tm z) := h1
        _ ≤ C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f :=
            mul_le_mul_of_nonneg_left hsub_sn (by positivity)
    · simp
  have hTm_coeff_bd : ∀ k : Fin d → ℕ,
      ‖jacobiCoeff α Tm_e k‖ ≤
        if (Function.coeffSupp k).card ≤ m then
          C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f
        else 0 := fun k ↦ by
    split_ifs with hkm
    · have hTm_sob := memWeightedSobolev_torusAnovaTruncFun (m := m) (r := r) hf_sum hf_sob
      have hTm_sn := sobolevNorm_torusAnovaTruncFun_le (m := m) (r := r) hf_sum hf_sob
      have h1 := hC_jac Tm hTm_cont hTm_sob k
      calc ‖jacobiCoeff α Tm_e k‖
          ≤ C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r Tm := h1
        _ ≤ C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f :=
            mul_le_mul_of_nonneg_left hTm_sn (by positivity)
    · have hgt : m < (Function.coeffSupp k).card := Nat.lt_of_not_ge hkm
      rw [jacobiCoeff_torusAnovaTruncFun_eq_zero hα' hf_sum hgt, norm_zero]
  have hB_bd_of : ∀ {h : (Fin d → ℝ) → ℂ},
      (∀ k, ‖jacobiCoeff α h k‖ ≤
        if (Function.coeffSupp k).card ≤ m then
          C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f
        else 0) →
      ∀ (k : Fin d → ℕ) (y : Fin d → ℝ), (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
        ‖jacobiCoeff α h k * ((anovaProdPoly d α k y : ℝ) : ℂ)‖ ≤ Bfn k := by
    intro h hh_bd k y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsn_nn : 0 ≤ sobolevNorm d r f := sobolevNorm_nonneg d r f
    have hk_bd : ‖jacobiCoeff α h k‖ ≤
        C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f := by
      have := hh_bd k
      split_ifs at this
      · exact this
      · exact this.trans (by positivity)
    have hpoly := abs_anovaProdPoly_le_prod_envelope d hα k hy
    calc ‖jacobiCoeff α h k‖ * |anovaProdPoly d α k y|
        ≤ (C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f) *
            (E₁ ^ d * ∏ j : Fin d, (1 + (k j : ℝ)) ^ (α + 1 / 2)) :=
          mul_le_mul hk_bd hpoly (abs_nonneg _) (by positivity)
      _ = (C_jac * E₁ ^ d * sobolevNorm d r f) *
            ((∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) *
              (∏ j : Fin d, (1 + (k j : ℝ)) ^ (α + 1 / 2))) := by ring
      _ = Bfn k := by rw [hrpow_id k]
  obtain ⟨hs_tail, hbd_tail⟩ := sum_rpow_beta_tail_le hm hmd hmN hbeta
  have he_inj : Function.Injective (fun k : {k : Fin d → ℕ //
      k ∉ KNmdFinset d N m ∧ (Function.coeffSupp k).card ≤ m} ↦
      (⟨k.1, k.2.1⟩ : {k : Fin d → ℕ // k ∉ KNmdFinset d N m})) := by
    intro a b h; exact Subtype.ext (congrArg (fun z ↦ z.1) h)
  let e_sub : {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧ (Function.coeffSupp k).card ≤ m} ↪
      {k : Fin d → ℕ // k ∉ KNmdFinset d N m} :=
    ⟨fun k ↦ ⟨k.1, k.2.1⟩, he_inj⟩
  let g_dom : {k : Fin d → ℕ // k ∉ KNmdFinset d N m} → ℝ := fun k ↦
    if (Function.coeffSupp k.1).card ≤ m then
      (C_jac * E₁ ^ d * sobolevNorm d r f) * ∏ j : Fin d, (1 + (k.1 j : ℝ)) ^ β
    else 0
  have hcomp : g_dom ∘ e_sub = fun k ↦
      (C_jac * E₁ ^ d * sobolevNorm d r f) * ∏ j : Fin d, (1 + (k.1 j : ℝ)) ^ β := by
    ext k; dsimp [g_dom, e_sub]
    split_ifs with hkm
    · rfl
    · exact absurd k.2.2 hkm
  have hrange : ∀ k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m},
      k ∉ Set.range e_sub → g_dom k = 0 := by
    intro k hk; dsimp [g_dom]
    split_ifs with hkm
    · exact absurd ⟨⟨k.1, k.2, hkm⟩, rfl⟩ hk
    · rfl
  have hs_dom : Summable g_dom := by
    rw [← Function.Injective.summable_iff e_sub.injective hrange, hcomp]
    exact hs_tail.mul_left _
  have htsum_dom : ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m}, g_dom k =
      (C_jac * E₁ ^ d * sobolevNorm d r f) *
        ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m ∧ (Function.coeffSupp k).card ≤ m},
          ∏ j : Fin d, (1 + (k.1 j : ℝ)) ^ β := by
    rw [← tsum_mul_left, ← hcomp]
    exact (e_sub.injective.tsum_eq (Function.support_subset_iff'.mpr hrange)).symm
  have hproj_tail_of : ∀ {h : (Fin d → ℝ) → ℂ}, Continuous h →
      (∀ k, ‖jacobiCoeff α h k‖ ≤
        if (Function.coeffSupp k).card ≤ m then
          C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f
        else 0) →
      ‖h x - jacobiProj N m α h x‖ ≤
        (C_jac * E₁ ^ d * sobolevNorm d r f) *
          ((2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1))) *
            ((N : ℝ) + 1) ^ (β + 1)) := by
    intro h hh_cont hh_bd
    have h1 := norm_sub_jacobiProj_le_tsum_on_Icc (N := N) (m := m) hα' hh_cont hB_sum
      (hB_bd_of hh_bd) hx
    have hterm_le : ∀ k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m},
        ‖jacobiCoeff α h k.1 * ((anovaProdPoly d α k.1 x : ℝ) : ℂ)‖ ≤ g_dom k := by
      intro k
      dsimp [g_dom]
      by_cases hkm : (Function.coeffSupp k.1).card ≤ m
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hkm hc]
        exact hB_bd_of hh_bd k.1 x hx
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hkm]
        have h0 : ‖jacobiCoeff α h k.1‖ ≤ 0 := by
          have := hh_bd k.1; rwa [ite_eq_right_iff.mpr fun hc ↦ absurd hc hkm] at this
        have h0' : ‖jacobiCoeff α h k.1‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [norm_mul, h0', zero_mul]
    have hsum_term : Summable (fun k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m} ↦
        ‖jacobiCoeff α h k.1 * ((anovaProdPoly d α k.1 x : ℝ) : ℂ)‖) :=
      hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    refine h1.trans ((hsum_term.tsum_le_tsum hterm_le hs_dom).trans ?_)
    rw [htsum_dom]
    exact mul_le_mul_of_nonneg_left hbd_tail
      (mul_nonneg (mul_nonneg hC_jac_pos.le (pow_nonneg hE₁_pos.le d)) (sobolevNorm_nonneg d r f))
  have hrm_pos : 0 < r - m := by dsimp [r] at hmr ⊢; linarith
  have hD_nn : 0 ≤ DConst N α := zero_le_one.trans (one_le_DConst hα (Or.inl (hm.trans hmN)))
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hg_tail := hproj_tail_of hg_cont hg_coeff_bd
  have hTm_tail := hproj_tail_of hTm_e_cont hTm_coeff_bd
  have hp_le : β + 1 ≤ (m : ℝ) * (α + 1 / 2) - (r - m) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have ha12 : 0 ≤ α + 1 / 2 := by linarith
    have hmul : α + 1 / 2 ≤ (m : ℝ) * (α + 1 / 2) := le_mul_of_one_le_left ha12 hm1
    dsimp [β]; linarith
  have hdom_N := DConst_tail_factor_dom hm hmd hmN hα hmr hp_le
  have hsn_le : sobolevNorm d r f ≤ torusL2Norm d f + sobolevNorm d r f :=
    le_add_of_nonneg_left (torusL2Norm_nonneg d f)
  have htail_comb : ‖g_m x - jacobiProj N m α g_m x‖ + ‖Tm_e x - jacobiProj N m α Tm_e x‖ ≤
      C_tail * (((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) / (r - m)) *
        (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
    have hsum2 := add_le_add hg_tail hTm_tail
    have htwo :
        (C_jac * E₁ ^ d * sobolevNorm d r f) *
            ((2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1))) *
              ((N : ℝ) + 1) ^ (β + 1)) +
          (C_jac * E₁ ^ d * sobolevNorm d r f) *
            ((2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1))) *
              ((N : ℝ) + 1) ^ (β + 1)) =
          (2 * C_jac * E₁ ^ d *
            (2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)))) *
            ((N : ℝ) + 1) ^ (β + 1) * sobolevNorm d r f := by ring
    have hbm_pos : 0 < -β - 1 := by dsimp [β, r] at hbeta ⊢; linarith
    have hfront_nn : 0 ≤ 2 * C_jac * E₁ ^ d *
        (2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1))) := by positivity
    rw [htwo] at hsum2
    refine hsum2.trans ?_
    calc (2 * C_jac * E₁ ^ d *
            (2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)))) *
            ((N : ℝ) + 1) ^ (β + 1) * sobolevNorm d r f
        ≤ (2 * C_jac * E₁ ^ d *
            (2 ^ d * (d : ℝ) * S1 ^ d * (1 + (-β - 1)⁻¹) * (d : ℝ) ^ (-(β + 1)))) *
            ((2 ^ (d * (α + 1 / 2)) * r) *
              ((DConst N α) ^ m * (m : ℝ) / (r - m) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m))) *
            (torusL2Norm d f + sobolevNorm d r f) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdom_N hfront_nn) hsn_le
            (sobolevNorm_nonneg d r f) (by positivity)
      _ = C_tail * (((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) /
            (r - m)) * (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by dsimp [C_tail]; ring
  calc ‖f_e x - jacobiProj N m α f_e x‖
      ≤ (‖h_rem x‖ + ‖g_m x‖) +
          (‖g_m x - jacobiProj N m α g_m x‖ + ‖Tm_e x - jacobiProj N m α Tm_e x‖) := htri
    _ ≤ C_tr * (2 ^ (-r * ((m : ℝ) + 1)) * wienerWeightNorm d s f) +
          C_tail * (((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) /
            (r - m)) * (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := add_le_add htr_part htail_comb
    _ ≤ C * (2 ^ (-r * ((m : ℝ) + 1)) * wienerWeightNorm d s f) +
          C * (((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) /
            (r - m)) * (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (by positivity) (wienerWeightNorm_nonneg d s f))
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by
            have : 0 ≤ torusL2Norm d f + sobolevNorm d r f :=
              add_nonneg (torusL2Norm_nonneg _ _) (sobolevNorm_nonneg _ _ _)
            positivity)
    _ = C * (2 ^ (-r * ((m : ℝ) + 1)) * wienerWeightNorm d s f +
          ((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by ring

private lemma norm_sub_jacobiProj_le_case_gt {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s)
    (hbeta : -1 < α + 1 / 2 - (s + (d : ℝ) / 2)) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f → MemWeightedWiener d s f →
        ∀ x : Fin d → ℝ, (∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) →
          ‖f (torusEmbed d x) - jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x‖ ≤
            C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * wienerWeightNorm d s f +
              ((torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) *
                (DConst N α) ^ m * (m : ℝ) / (s + (d : ℝ) / 2 - m)) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) := by
  let r : ℝ := s + (d : ℝ) / 2
  let β : ℝ := α + 1 / 2 - r
  have hr_half : 1 / 2 < r := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  obtain ⟨C_emb, hC_emb_pos, hC_emb⟩ := norm_torus_eval_le_sobolevNorm hd hs
  obtain ⟨C_jac, hC_jac_pos, hC_jac⟩ := norm_jacobiCoeff_le_prod_rpow d hα hr_half
  let E₁ : ℝ := pTildeEnvelopeConst α
  have hE₁_pos : 0 < E₁ := pTildeEnvelopeConst_pos hα
  let C : ℝ := (C_emb + C_jac * E₁ ^ d * (2 ^ d * (1 + (β + 1)⁻¹) ^ d)) *
    (2 ^ (d * (α + 1 / 2)) * r)
  have hbp_pos : 0 < β + 1 := by dsimp [β, r] at hbeta ⊢; linarith
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun m N hm hmd hmN hmr f hf_cont hf_sob _ x hx ↦ ?_⟩
  let f_e : (Fin d → ℝ) → ℂ := fun y ↦ f (torusEmbed d y)
  have hf_x : ‖f_e x‖ ≤ C_emb * sobolevNorm d r f := hC_emb f hf_cont hf_sob (torusEmbed d x)
  have hdom_1 := one_le_DConst_tail_factor hm hmd hmN hα hmr hbeta.le
  have hrm_pos : 0 < r - m := by dsimp [r] at hmr ⊢; linarith
  have hD_nn : 0 ≤ DConst N α := zero_le_one.trans (one_le_DConst hα (Or.inl (hm.trans hmN)))
  have hfx_bd : ‖f_e x‖ ≤ C_emb * (2 ^ (d * (α + 1 / 2)) * r) *
      ((DConst N α) ^ m * (m : ℝ) / (r - m) *
        (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
      sobolevNorm d r f := by
    calc ‖f_e x‖ ≤ C_emb * sobolevNorm d r f := hf_x
      _ = C_emb * 1 * sobolevNorm d r f := by ring
      _ ≤ C_emb * ((2 ^ (d * (α + 1 / 2)) * r) *
            ((DConst N α) ^ m * (m : ℝ) / (r - m) *
              (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m))) *
            sobolevNorm d r f :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdom_1 hC_emb_pos.le)
            (sobolevNorm_nonneg d r f)
      _ = C_emb * (2 ^ (d * (α + 1 / 2)) * r) *
            ((DConst N α) ^ m * (m : ℝ) / (r - m) *
              (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
            sobolevNorm d r f := by ring
  have hrpow_id : ∀ k : Fin d → ℕ,
      (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (α + 1 / 2)) =
        ∏ j : Fin d, (1 + (k j : ℝ)) ^ β := fun k ↦ by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (k j : ℝ))]
    congr 1; dsimp [β]; ring
  have hproj_sum : ‖jacobiProj N m α f_e x‖ ≤
      (C_jac * E₁ ^ d * sobolevNorm d r f) *
        ∑ k ∈ KNmdFinset d N m, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β := by
    rw [jacobiProj_def]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ KNmdFinset d N m, ‖jacobiCoeff α f_e k * ((anovaProdPoly d α k x : ℝ) : ℂ)‖
        ≤ ∑ k ∈ KNmdFinset d N m,
            (C_jac * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r f) *
              (E₁ ^ d * ∏ j : Fin d, (1 + (k j : ℝ)) ^ (α + 1 / 2)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hC_jac f hf_cont hf_sob k)
            (abs_anovaProdPoly_le_prod_envelope d hα k hx) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hC_jac_pos.le (Finset.prod_nonneg fun _ _ ↦ by positivity))
              (sobolevNorm_nonneg d r f))
      _ = ∑ k ∈ KNmdFinset d N m,
            (C_jac * E₁ ^ d * sobolevNorm d r f) * ∏ j : Fin d, (1 + (k j : ℝ)) ^ β := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hrpow_id k]; ring
      _ = (C_jac * E₁ ^ d * sobolevNorm d r f) *
            ∑ k ∈ KNmdFinset d N m, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β :=
          (Finset.mul_sum _ _ _).symm
  have hKsum := sum_KNmdFinset_prod_rpow_le d m N hbeta
  have hp_le : (m : ℝ) * (β + 1) ≤ (m : ℝ) * (α + 1 / 2) - (r - m) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hnn : 0 ≤ ((m : ℝ) - 1) * r := mul_nonneg (by linarith) hr_pos.le
    dsimp [β]; nlinarith
  have hdom_N := DConst_tail_factor_dom hm hmd hmN hα hmr hp_le
  have hproj_bd : ‖jacobiProj N m α f_e x‖ ≤
      C_jac * E₁ ^ d * (2 ^ d * (1 + (β + 1)⁻¹) ^ d) * (2 ^ (d * (α + 1 / 2)) * r) *
        ((DConst N α) ^ m * (m : ℝ) / (r - m) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
        sobolevNorm d r f := by
    have hfront_nn : 0 ≤ C_jac * E₁ ^ d * (2 ^ d * (1 + (β + 1)⁻¹) ^ d) := by positivity
    refine hproj_sum.trans ?_
    calc (C_jac * E₁ ^ d * sobolevNorm d r f) *
            ∑ k ∈ KNmdFinset d N m, ∏ j : Fin d, (1 + (k j : ℝ)) ^ β
        ≤ (C_jac * E₁ ^ d * sobolevNorm d r f) *
            ((2 ^ d * (1 + (β + 1)⁻¹) ^ d) * ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1))) :=
          mul_le_mul_of_nonneg_left hKsum
            (mul_nonneg (mul_nonneg hC_jac_pos.le (pow_nonneg hE₁_pos.le d))
              (sobolevNorm_nonneg d r f))
      _ = (C_jac * E₁ ^ d * (2 ^ d * (1 + (β + 1)⁻¹) ^ d)) *
            ((N : ℝ) + 1) ^ ((m : ℝ) * (β + 1)) * sobolevNorm d r f := by ring
      _ ≤ (C_jac * E₁ ^ d * (2 ^ d * (1 + (β + 1)⁻¹) ^ d)) *
            ((2 ^ (d * (α + 1 / 2)) * r) *
              ((DConst N α) ^ m * (m : ℝ) / (r - m) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m))) *
            sobolevNorm d r f :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdom_N hfront_nn)
            (sobolevNorm_nonneg d r f)
      _ = C_jac * E₁ ^ d * (2 ^ d * (1 + (β + 1)⁻¹) ^ d) * (2 ^ (d * (α + 1 / 2)) * r) *
            ((DConst N α) ^ m * (m : ℝ) / (r - m) *
              (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
            sobolevNorm d r f := by ring
  have hsn_le : sobolevNorm d r f ≤ torusL2Norm d f + sobolevNorm d r f :=
    le_add_of_nonneg_left (torusL2Norm_nonneg d f)
  have htri := (norm_sub_le (f_e x) (jacobiProj N m α f_e x)).trans (add_le_add hfx_bd hproj_bd)
  have hcomb :
      C_emb * (2 ^ (d * (α + 1 / 2)) * r) *
          ((DConst N α) ^ m * (m : ℝ) / (r - m) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
          sobolevNorm d r f +
        C_jac * E₁ ^ d * (2 ^ d * (1 + (β + 1)⁻¹) ^ d) * (2 ^ (d * (α + 1 / 2)) * r) *
          ((DConst N α) ^ m * (m : ℝ) / (r - m) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
          sobolevNorm d r f =
      C * (((DConst N α) ^ m * (m : ℝ) / (r - m)) *
        (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
        sobolevNorm d r f := by dsimp [C]; ring
  rw [hcomb] at htri
  have hmain_le :
      C * (((DConst N α) ^ m * (m : ℝ) / (r - m)) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
        sobolevNorm d r f ≤
      C * (((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) / (r - m)) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
    calc C * (((DConst N α) ^ m * (m : ℝ) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
          sobolevNorm d r f
        ≤ C * (((DConst N α) ^ m * (m : ℝ) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) *
            (torusL2Norm d f + sobolevNorm d r f) :=
          mul_le_mul_of_nonneg_left hsn_le (by positivity)
      _ = C * (((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by ring
  refine htri.trans (hmain_le.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (wienerWeightNorm_nonneg d s f))

private lemma norm_sub_jacobiProj_le_case_eq {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s)
    (hbeta : α + 1 / 2 - (s + (d : ℝ) / 2) = -1) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f → MemWeightedWiener d s f →
        ∀ x : Fin d → ℝ, (∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) →
          ‖f (torusEmbed d x) - jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x‖ ≤
            C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * wienerWeightNorm d s f +
              ((torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) *
                (DConst N α) ^ m * (m : ℝ) / (s + (d : ℝ) / 2 - m)) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) := by
  let r : ℝ := s + (d : ℝ) / 2
  by_cases hα0 : 0 ≤ α
  · have hr_half : 1 / 2 < r := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp [r]; linarith
    obtain ⟨C_emb, hC_emb_pos, hC_emb⟩ := norm_torus_eval_le_sobolevNorm hd hs
    obtain ⟨C_ms, hC_ms_pos, hC_ms⟩ := summable_tsum_prod_rpow_norm_sq_jacobiCoeff_le d hα0 hr_half
    let E₁ : ℝ := pTildeEnvelopeConst α
    have hE₁_pos : 0 < E₁ := pTildeEnvelopeConst_pos hα
    have h1d := tsum_rpow_neg_shift_le (q := 2) (by norm_num) (L := 1) le_rfl
    have hsum_1d : Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-2 : ℝ)) :=
      h1d.1.congr fun n ↦ by simp only [Nat.cast_add, Nat.cast_one]
    have hpi := summable_pi_prod_fin_nat (fun (_ : Fin d) (n : ℕ) ↦ (1 + (n : ℝ)) ^ (-2 : ℝ))
      (fun _ _ ↦ by positivity) (fun _ ↦ hsum_1d)
    let S2 : ℝ := ∑' n : ℕ, (1 + (n : ℝ)) ^ (-2 : ℝ)
    have hS2_ge1 : 1 ≤ S2 := by simpa [S2] using hsum_1d.le_tsum 0 fun _ _ ↦ by positivity
    let C_crit : ℝ := E₁ ^ d * Real.sqrt (C_ms * S2 ^ d)
    have hC_crit_pos : 0 < C_crit := by positivity
    let C : ℝ := (C_emb + C_crit) * (2 ^ (d * (α + 1 / 2)) * r)
    have hr_pos : 0 < r := by linarith
    refine ⟨C, by positivity, fun m N hm hmd hmN hmr f hf_cont hf_sob _ x hx ↦ ?_⟩
    let f_e : (Fin d → ℝ) → ℂ := fun y ↦ f (torusEmbed d y)
    have hf_x : ‖f_e x‖ ≤ C_emb * sobolevNorm d r f := hC_emb f hf_cont hf_sob (torusEmbed d x)
    obtain ⟨_, hms⟩ := hC_ms f hf_cont hf_sob
    have hcs_sq :
        (∑ k ∈ KNmdFinset d N m,
            ((∏ j : Fin d, (1 + (k j : ℝ)) ^ r) * ‖jacobiCoeff α f_e k‖) *
              (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-1 : ℝ))) ^ 2 ≤
          C_ms * S2 ^ d * (sobolevNorm d r f) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (KNmdFinset d N m)
        (fun k ↦ (∏ j : Fin d, (1 + (k j : ℝ)) ^ r) * ‖jacobiCoeff α f_e k‖)
        (fun k ↦ ∏ j : Fin d, (1 + (k j : ℝ)) ^ (-1 : ℝ))
      have hterm1 :
          ∑ k ∈ KNmdFinset d N m,
              ((∏ j : Fin d, (1 + (k j : ℝ)) ^ r) * ‖jacobiCoeff α f_e k‖) ^ 2 ≤
            C_ms * (sobolevNorm d r f) ^ 2 := by
        have hrew : (fun k : Fin d → ℕ ↦
            ((∏ j : Fin d, (1 + (k j : ℝ)) ^ r) * ‖jacobiCoeff α f_e k‖) ^ 2) =
            fun k ↦ (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) * ‖jacobiCoeff α f_e k‖ ^ 2 := by
          ext k; rw [mul_pow, ← Finset.prod_pow]; congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), mul_comm r ((2 : ℕ) : ℝ)]
          norm_num
        rw [hrew, sobolevNorm_sq d r f]
        have hs_full := (hC_ms f hf_cont hf_sob).1
        exact (hs_full.sum_le_tsum (KNmdFinset d N m) fun _ _ ↦ by positivity).trans hms
      have hterm2 :
          ∑ k ∈ KNmdFinset d N m, (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-1 : ℝ)) ^ 2 ≤ S2 ^ d := by
        have hrew : (fun k : Fin d → ℕ ↦ (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-1 : ℝ)) ^ 2) =
            fun k ↦ ∏ j : Fin d, (1 + (k j : ℝ)) ^ (-2 : ℝ) := by
          ext k; rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hrew]
        refine (hpi.1.sum_le_tsum (KNmdFinset d N m) fun _ _ ↦ by positivity).trans_eq ?_
        rw [hpi.2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact hcs.trans (by
        calc (∑ k ∈ KNmdFinset d N m, _) * (∑ k ∈ KNmdFinset d N m, _)
            ≤ (C_ms * (sobolevNorm d r f) ^ 2) * S2 ^ d :=
              mul_le_mul hterm1 hterm2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = C_ms * S2 ^ d * (sobolevNorm d r f) ^ 2 := by ring)
    have hcs_sqrt :
        ∑ k ∈ KNmdFinset d N m,
            ((∏ j : Fin d, (1 + (k j : ℝ)) ^ r) * ‖jacobiCoeff α f_e k‖) *
              (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-1 : ℝ)) ≤
          Real.sqrt (C_ms * S2 ^ d) * sobolevNorm d r f := by
      have hnn : 0 ≤ ∑ k ∈ KNmdFinset d N m,
          ((∏ j : Fin d, (1 + (k j : ℝ)) ^ r) * ‖jacobiCoeff α f_e k‖) *
            (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-1 : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc ∑ k ∈ KNmdFinset d N m, _
          = Real.sqrt ((∑ k ∈ KNmdFinset d N m, _) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (C_ms * S2 ^ d * (sobolevNorm d r f) ^ 2) := Real.sqrt_le_sqrt hcs_sq
        _ = Real.sqrt (C_ms * S2 ^ d) * sobolevNorm d r f := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sobolevNorm_nonneg d r f)]
    have hrpow_id : ∀ k : Fin d → ℕ,
        (∏ j : Fin d, (1 + (k j : ℝ)) ^ (α + 1 / 2)) =
          (∏ j : Fin d, (1 + (k j : ℝ)) ^ r) * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-1 : ℝ)) := by
      intro k; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (k j : ℝ))]
      congr 1; dsimp [r] at hbeta ⊢; linarith
    have hproj_bd : ‖jacobiProj N m α f_e x‖ ≤ C_crit * sobolevNorm d r f := by
      rw [jacobiProj_def]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ KNmdFinset d N m, ‖jacobiCoeff α f_e k * ((anovaProdPoly d α k x : ℝ) : ℂ)‖
          ≤ ∑ k ∈ KNmdFinset d N m,
              ‖jacobiCoeff α f_e k‖ * (E₁ ^ d * ∏ j : Fin d, (1 + (k j : ℝ)) ^ (α + 1 / 2)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (abs_anovaProdPoly_le_prod_envelope d hα k hx)
              (norm_nonneg _)
        _ = E₁ ^ d * ∑ k ∈ KNmdFinset d N m,
              ((∏ j : Fin d, (1 + (k j : ℝ)) ^ r) * ‖jacobiCoeff α f_e k‖) *
                (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-1 : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hrpow_id k]; ring
        _ ≤ E₁ ^ d * (Real.sqrt (C_ms * S2 ^ d) * sobolevNorm d r f) :=
            mul_le_mul_of_nonneg_left hcs_sqrt (by positivity)
        _ = C_crit * sobolevNorm d r f := by dsimp [C_crit]; ring
    have htot_sn : ‖f_e x - jacobiProj N m α f_e x‖ ≤ (C_emb + C_crit) * sobolevNorm d r f := by
      calc ‖f_e x - jacobiProj N m α f_e x‖ ≤ ‖f_e x‖ + ‖jacobiProj N m α f_e x‖ :=
            norm_sub_le _ _
        _ ≤ C_emb * sobolevNorm d r f + C_crit * sobolevNorm d r f :=
            add_le_add hf_x hproj_bd
        _ = (C_emb + C_crit) * sobolevNorm d r f := by ring
    have hdom_1 := one_le_DConst_tail_factor hm hmd hmN hα hmr hbeta.ge
    have hsn_le : sobolevNorm d r f ≤ torusL2Norm d f + sobolevNorm d r f :=
      le_add_of_nonneg_left (torusL2Norm_nonneg d f)
    have hrm_pos : 0 < r - m := by dsimp [r] at hmr ⊢; linarith
    have hD_nn : 0 ≤ DConst N α := zero_le_one.trans (one_le_DConst hα (Or.inl (hm.trans hmN)))
    calc ‖f_e x - jacobiProj N m α f_e x‖
        ≤ (C_emb + C_crit) * sobolevNorm d r f := htot_sn
      _ = (C_emb + C_crit) * 1 * sobolevNorm d r f := by ring
      _ ≤ (C_emb + C_crit) * ((2 ^ (d * (α + 1 / 2)) * r) *
            ((DConst N α) ^ m * (m : ℝ) / (r - m) *
              (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m))) *
            (torusL2Norm d f + sobolevNorm d r f) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdom_1 (by positivity)) hsn_le
            (sobolevNorm_nonneg d r f) (by positivity)
      _ = C * (((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) / (r - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
          dsimp [C]; ring
      _ ≤ C * (2 ^ (-r * ((m : ℝ) + 1)) * wienerWeightNorm d s f +
            ((torusL2Norm d f + sobolevNorm d r f) * (DConst N α) ^ m * (m : ℝ) / (r - m)) *
              (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (r - m)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_add_of_nonneg_left (mul_nonneg (by positivity) (wienerWeightNorm_nonneg d s f))
  · refine ⟨1, one_pos, fun m _ hm _ _ hmr _ _ _ _ _ _ ↦ ?_⟩
    exfalso
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

end ThreeRegimeBounds

/-! ### 3. Theorem 3 (`L^∞` Error Estimate) -/

/-- Theorem 3 (`\label{th:quality}`, uniform `L^∞` part): for `1 ≤ d`, `α ≥ -1/2`, `s > 0`,
`1 ≤ m ≤ min d N`, and `m + 1 < s + d/2`, any continuous `f ∈ H^{s + d/2}(I^d) ∩ 𝒜^s(I^d)`
satisfies the uniform `L^∞(I^d)` Jacobi–ANOVA projection error bound with a constant `C > 0`
depending only on `(α, d, s)`. -/
theorem norm_sub_jacobiProj_le {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f → MemWeightedWiener d s f →
        ∀ x : Fin d → ℝ, (∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) →
          ‖f (torusEmbed d x) - jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x‖ ≤
            C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * wienerWeightNorm d s f +
              ((torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) *
                (DConst N α) ^ m * (m : ℝ) / (s + (d : ℝ) / 2 - m)) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) := by
  rcases lt_trichotomy (α + 1 / 2 - (s + (d : ℝ) / 2)) (-1) with hlt | heq | hgt
  · exact norm_sub_jacobiProj_le_case_lt hd hα hs hlt
  · exact norm_sub_jacobiProj_le_case_eq hd hα hs heq
  · exact norm_sub_jacobiProj_le_case_gt hd hα hs hgt

/-- Real-vs-complex identity for the Jacobi–ANOVA projection residual on real-valued torus
functions. -/
theorem jacobiProjReal_sub_eq_complex_sub {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_im : ∀ z : UnitAddTorus (Fin d), (f z).im = 0) (x : Fin d → ℝ) :
    ((f (torusEmbed d x)).re -
        jacobiProjReal N m α (fun y ↦ (f (torusEmbed d y)).re) x : ℝ) =
      f (torusEmbed d x) - jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x := by
  have hf_e_cont : Continuous (fun y ↦ f (torusEmbed d y)) := hf_cont.comp (continuous_torusEmbed d)
  have hf_lp : MemLp (fun y ↦ f (torusEmbed d y)) 2 (prodJacobiMeasure d α) :=
    memLp_two_of_continuous hα hf_e_cont
  have hp := jacobiProj_eq_re_add_im (N := N) (m := m) hα hf_lp x
  have him0 : jacobiProjReal N m α (fun y ↦ (f (torusEmbed d y)).im) x = 0 := by
    rw [jacobiProjReal_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcoeff0 : jacobiCoeffReal α (fun y ↦ (f (torusEmbed d y)).im) k = 0 := by
      rw [jacobiCoeffReal_def, weightedL2Inner_def]
      have h0 : (fun y ↦ (f (torusEmbed d y)).im * anovaProdPoly d α k y) = fun _ ↦ 0 := by
        ext y; rw [hf_im (torusEmbed d y), zero_mul]
      rw [h0, integral_zero]
    rw [hcoeff0, zero_mul]
  rw [him0, Complex.ofReal_zero, mul_zero, add_zero] at hp
  have hf_eq : ((f (torusEmbed d x)).re : ℂ) = f (torusEmbed d x) :=
    Complex.ext rfl (hf_im _).symm
  push_cast
  rw [hf_eq, ← hp]

/-- Real-valued version of Theorem 3 uniform `L^∞(I^d)` error bound. -/
theorem abs_sub_jacobiProjReal_le {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) :
    ∃ C > 0, ∀ (m N : ℕ), 1 ≤ m → m ≤ d → m ≤ N → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
        (∀ z : UnitAddTorus (Fin d), (f z).im = 0) →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f → MemWeightedWiener d s f →
        ∀ x : Fin d → ℝ, (∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) →
          |(f (torusEmbed d x)).re -
            jacobiProjReal N m α (fun y ↦ (f (torusEmbed d y)).re) x| ≤
            C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * wienerWeightNorm d s f +
              ((torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) *
                (DConst N α) ^ m * (m : ℝ) / (s + (d : ℝ) / 2 - m)) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) := by
  obtain ⟨C, hC_pos, hC⟩ := norm_sub_jacobiProj_le hd hα hs
  refine ⟨C, hC_pos, fun m N hm hmd hmN hmr f hf_cont hf_im hf_sob hf_wien x hx ↦ ?_⟩
  have h1 := hC m N hm hmd hmN hmr f hf_cont hf_sob hf_wien x hx
  have heq := jacobiProjReal_sub_eq_complex_sub (N := N) (m := m) (by linarith : -1 < α)
    hf_cont hf_im x
  rw [← heq, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

end

end Papers.arxiv_2208_02891

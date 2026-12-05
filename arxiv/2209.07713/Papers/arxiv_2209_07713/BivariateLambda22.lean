module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Papers.arxiv_2209_07713.AuxSeriesI
public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.HypergeometricLemmas
public import Papers.arxiv_2209_07713.RestrictedBipartitions
import PaperLib.Analysis.QCalculus.AnalyticBailey

/-!
# Bivariate Generating Function for $\Lambda^{2,2}$, Corollary 1.3(2), and Errata Counterexamples

This module formalizes Theorem 1.2(2), Corollary 1.3(2) (labeled `\label{coro:1.4}` in the TeX
source), Corollary 4.2, and the total univariate generating function `\eqref{q_2(1)}` of
Chern--Li--Stanton--Xue--Yee (`arXiv:2209.07713`) under standard Lean axioms, building on
`AuxSeriesI`.

## Main declarations

- `bivariateGenFun_two_two_sub_mul_inv_eval`, `bivariateGenFun_two_two_add_mul_inv_eval`,
  `bivariateGenFun_two_two_eq_qPochhammerInf`, `bivariateGenFun_two_two_eq_tprod`,
  `thm_one_two_two_etLambdaSet`, `thm_one_two_two_literal_false`: repaired bivariate generating
  function for $\Lambda^{2,2}$ and counterexample to the literal printed `\eqref{eq:1.3}`.
- `residueGenFun_two_two_eq_qPochhammerInf`, `residueGenFun_two_two_eq_tprod`,
  `coro_one_three_two_etLambdaResidueSet`, `coro_one_three_two_literal_false`: repaired
  fixed-residue generating function for $\Lambda_\omega^{2,2}$ and counterexample to the literal
  printed `\eqref{number2}` / `\eqref{coro-number2}`.
- `bivariateGenFun_two_two_coeff_zero_add_one_identity`, `tsum_card_lambdaSet_two_two_eq`,
  `tsum_card_etLambdaSet_two_two_eq`: Corollary 4.2 and the univariate identity `\eqref{q_2(1)}`.
- `bivariateGenFun_two_two_witness`, `etLambdaResidueSet_two_two_witness`: concrete non-vacuity
  witnesses over $\mathbb{R}$ and on `etLambdaResidueSet 2 2 1 1`.

## Source correspondence

- `main.tex`: Theorem 1.2 (`\eqref{eq:1.3}`, lines 222–224),
  Corollary 1.3 (`\label{coro:1.4}`, `\eqref{number2}`, line 242), Section 4 intro
  (`\eqref{eq:Lambda22-bi-gf}` at line 775, Corollary 4.2 at lines 793–804, `\eqref{q_2(1)}` at
  line 812), Section 4.2 (lines 1023–1138), and Section 4.3 (`\eqref{coro-number2}`,
  lines 1140–1159).

## Formalization Notes

- In `\eqref{eq:1.3}` (`main.tex:222–224`), the printed product places the sum `+` inside the
  infinite product (so the $n$-th factor tends to $2 \ne 1$ and the product diverges) and pulls
  $\prod (1 + x^{2n-1})$ across both summands rather than $\prod (1 - x^{2n-1})$ on the second
  summand; disproved at $y = 1, x = 1/2$ in `thm_one_two_two_literal_false` and proved in repaired
  form matching `\eqref{eq:Lambda22-bi-gf}` in `thm_one_two_two_etLambdaSet`.
- In `\eqref{number2}` (`main.tex:242`) and `\eqref{coro-number2}` (`main.tex:1148`), the printed
  formula omits the parity projection from the second summand of `\eqref{eq:Lambda22-bi-gf}`;
  disproved for every $\omega \in \mathbb{Z}$ at $q = 1/2$ in `coro_one_three_two_literal_false`
  and proved in repaired form in `residueGenFun_two_two_eq_qPochhammerInf` and
  `coro_one_three_two_etLambdaResidueSet`.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

private lemma norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma one_sub_pow_succ_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    1 - q ^ (m + 1) ≠ 0 := fun h0 ↦ by
  have hlt : ‖q ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma sq_sub_self_nonneg (ω : ℤ) : 0 ≤ ω ^ 2 - ω := by
  rcases le_or_gt ω 0 with h | h
  · nlinarith
  · have : 1 ≤ ω := by omega
    nlinarith

private lemma neg_one_zpow_even {K : Type*} [DivisionRing K] {n : ℤ} (h : Even n) :
    (-1 : K) ^ n = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [show k + k = 2 * k by ring, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]

private lemma neg_one_zpow_odd {K : Type*} [DivisionRing K] {n : ℤ} (h : Odd n) :
    (-1 : K) ^ n = -1 := by
  obtain ⟨k, rfl⟩ := h
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, neg_one_zpow_even ⟨k, by ring⟩, one_mul]

private lemma neg_one_zpow_neg {K : Type*} [DivisionRing K] (n : ℤ) :
    (-1 : K) ^ (-n) = (-1 : K) ^ n := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma qPochhammer_real_le_one {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) : TauCeti.qPochhammer a t n ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    exact (mul_le_of_le_one_right (TauCeti.qPochhammer_pos ha1 ht0 ht1.le m).le
      (by linarith [mul_nonneg ha0 (pow_nonneg ht0 m)])).trans ih

private lemma qPochhammerInf_real_pos {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < TauCeti.qPochhammerInf a t := by
  have htn : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  have han : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0]
  have hge : 0 ≤ TauCeti.qPochhammerInf a t :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer htn a)
      (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha1 ht0 ht1.le m).le)
  exact lt_of_le_of_ne hge (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one htn han).symm

private lemma tsum_zpow_sub_one_sub_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x : 𝕜} (hx : x ≠ 0) {f : ℤ → 𝕜}
    (hf1 : Summable fun ω : ℤ ↦ x ^ ω * f ω) (hf2 : Summable fun ω : ℤ ↦ x⁻¹ ^ ω * f ω) :
    (∑' ω : ℤ, (x ^ ω - x ^ (1 - ω)) * f ω) = ∑' ω : ℤ, x ^ ω * (f ω - f (1 - ω)) := by
  have h1m : Summable fun ω : ℤ ↦ x ^ (1 - ω) * f ω := (hf2.mul_left x).congr fun ω ↦ by
    rw [inv_zpow, zpow_sub₀ hx, zpow_one]; field_simp [hx]
  have h1m' : Summable fun ω : ℤ ↦ x ^ ω * f (1 - ω) :=
    ((Equiv.subLeft (1 : ℤ)).summable_iff.mpr h1m).congr fun ω ↦ by simp
  have hshift : (∑' ω : ℤ, x ^ (1 - ω) * f ω) = ∑' ω : ℤ, x ^ ω * f (1 - ω) := by
    rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq]; exact tsum_congr fun ω ↦ by simp
  calc (∑' ω : ℤ, (x ^ ω - x ^ (1 - ω)) * f ω)
      = (∑' ω : ℤ, x ^ ω * f ω) - ∑' ω : ℤ, x ^ (1 - ω) * f ω :=
        (tsum_congr fun ω ↦ sub_mul _ _ _).trans (hf1.tsum_sub h1m)
    _ = ∑' ω : ℤ, x ^ ω * (f ω - f (1 - ω)) := by
        rw [hshift, ← hf1.tsum_sub h1m']; exact tsum_congr fun ω ↦ (mul_sub _ _ _).symm

private lemma tsum_zpow_add_one_sub_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x : 𝕜} (hx : x ≠ 0) {f : ℤ → 𝕜}
    (hf1 : Summable fun ω : ℤ ↦ x ^ ω * f ω) (hf2 : Summable fun ω : ℤ ↦ x⁻¹ ^ ω * f ω) :
    (∑' ω : ℤ, (x ^ ω + x ^ (1 - ω)) * f ω) = ∑' ω : ℤ, x ^ ω * (f ω + f (1 - ω)) := by
  have h1m : Summable fun ω : ℤ ↦ x ^ (1 - ω) * f ω := (hf2.mul_left x).congr fun ω ↦ by
    rw [inv_zpow, zpow_sub₀ hx, zpow_one]; field_simp [hx]
  have h1m' : Summable fun ω : ℤ ↦ x ^ ω * f (1 - ω) :=
    ((Equiv.subLeft (1 : ℤ)).summable_iff.mpr h1m).congr fun ω ↦ by simp
  have hshift : (∑' ω : ℤ, x ^ (1 - ω) * f ω) = ∑' ω : ℤ, x ^ ω * f (1 - ω) := by
    rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq]; exact tsum_congr fun ω ↦ by simp
  calc (∑' ω : ℤ, (x ^ ω + x ^ (1 - ω)) * f ω)
      = (∑' ω : ℤ, x ^ ω * f ω) + ∑' ω : ℤ, x ^ (1 - ω) * f ω :=
        (tsum_congr fun ω ↦ add_mul _ _ _).trans (hf1.tsum_add h1m)
    _ = ∑' ω : ℤ, x ^ ω * (f ω + f (1 - ω)) := by
        rw [hshift, ← hf1.tsum_add h1m']; exact tsum_congr fun ω ↦ (mul_add _ _ _).symm


/-! ### 4. Bivariate Generating Function, Theorem 1.2(2), Corollaries 1.3(2) & 4.2, and Errata -/

private lemma q_sq_zpow_tri_eq_pow {K : Type*} [Field K] (q : K) (ω : ℤ) :
    (q ^ 2) ^ (ω * (ω - 1) / 2) = q ^ (ω ^ 2 - ω).toNat := by
  have hnn := sq_sub_self_nonneg ω
  have hdiv : 2 * (ω * (ω - 1) / 2) = ω ^ 2 - ω := by
    rcases Int.even_or_odd ω with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) by ring,
        Int.mul_ediv_cancel_left _ (by omega)]; ring
    · rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by ring,
        Int.mul_ediv_cancel_left _ (by omega)]; ring
  have hnonneg : 0 ≤ ω * (ω - 1) / 2 := by omega
  lift (ω * (ω - 1) / 2) to ℕ using hnonneg with m hm
  rw [zpow_natCast, ← pow_mul]; congr 1; omega

/-- Closed-form difference identity `\eqref{eq:G2-diff}`:
$G_2(x) - x G_2(x^{-1}) = (q; q^2)_\infty (x, x^{-1} q^2, q^2; q^2)_\infty / (q^2; q^2)_\infty$. -/
theorem bivariateGenFun_two_two_sub_mul_inv_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 2 2 x q - x * bivariateGenFun 2 2 x⁻¹ q =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf x (q ^ 2) *
        TauCeti.qPochhammerInf (x⁻¹ * q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  rw [bivariateGenFun_two_two_sub_mul_inv hx hq,
    tsum_zpow_sub_one_sub_mul hx (summable_zpow_mul_auxIMinus hx hq)
      (summable_zpow_mul_auxIMinus (inv_ne_zero hx) hq)]
  have hrew : (∑' ω : ℤ, x ^ ω * (auxIMinus ω q - auxIMinus (1 - ω) q)) =
      (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' ω : ℤ, (-1 : 𝕜) ^ ω * (q ^ 2) ^ (ω * (ω - 1) / 2) * x ^ ω := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ω ↦ by rw [auxIMinus_sub_one_sub ω hq, q_sq_zpow_tri_eq_pow]; ring
  rw [hrew, QCalculus.tsum_jacobi_triple_product (norm_sq_lt_one hq) hx, div_eq_inv_mul (q ^ 2) x]
  ring

/-- Closed-form sum identity `\eqref{eq:G2-sum}`:
$G_2(x) + x G_2(x^{-1}) = (-q; q^2)_\infty (-x, -x^{-1} q^2, q^2; q^2)_\infty /
(q^2; q^2)_\infty$. -/
theorem bivariateGenFun_two_two_add_mul_inv_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 2 2 x q + x * bivariateGenFun 2 2 x⁻¹ q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-x) (q ^ 2) *
        TauCeti.qPochhammerInf (-x⁻¹ * q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  rw [bivariateGenFun_two_two_add_mul_inv hx hq,
    tsum_zpow_add_one_sub_mul hx (summable_zpow_mul_auxIPlus hx hq)
      (summable_zpow_mul_auxIPlus (inv_ne_zero hx) hq)]
  have hrew : (∑' ω : ℤ, x ^ ω * (auxIPlus ω q + auxIPlus (1 - ω) q)) =
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' ω : ℤ, (q ^ 2) ^ (ω * (ω - 1) / 2) * x ^ ω := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ω ↦ by rw [auxIPlus_add_one_sub ω hq, q_sq_zpow_tri_eq_pow]; ring
  rw [hrew, QCalculus.tsum_jacobi_triple_product_pos (norm_sq_lt_one hq) hx,
    show -(q ^ 2) / x = -x⁻¹ * q ^ 2 by rw [div_eq_inv_mul]; ring]
  ring

/-- Bivariate generating function `\eqref{eq:Lambda22-bi-gf}` for $\Lambda^{2,2}$ in
$q$-Pochhammer form over any complete characteristic-zero nontrivially normed field. -/
theorem bivariateGenFun_two_two_eq_qPochhammerInf {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 2 2 x q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-x) (q ^ 2) *
          TauCeti.qPochhammerInf (-x⁻¹ * q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
          (2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) +
        TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf x (q ^ 2) *
          TauCeti.qPochhammerInf (x⁻¹ * q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
          (2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have h1 := bivariateGenFun_two_two_add_mul_inv_eval hx hq
  have h2 := bivariateGenFun_two_two_sub_mul_inv_eval hx hq
  apply mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0)
  calc (2 : 𝕜) * bivariateGenFun 2 2 x q
      = (bivariateGenFun 2 2 x q + x * bivariateGenFun 2 2 x⁻¹ q) +
          (bivariateGenFun 2 2 x q - x * bivariateGenFun 2 2 x⁻¹ q) := by ring
    _ = _ := by rw [h1, h2]; field_simp [two_ne_zero]

/-! #### Infinite-Product Helpers for Theorem 1.2(2) and Corollary 1.3(2) -/

private lemma multipliable_one_sub_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) : Multipliable fun n : ℕ ↦ 1 - a * q ^ n :=
  multipliable_one_sub_of_summable <|
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖).congr fun n ↦ by
      rw [norm_mul, norm_pow]

private lemma qPochhammerInf_div_self_eq_tprod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf q q =
      ∏' n : ℕ, (1 - a * q ^ n) / (1 - q ^ (n + 1)) := by
  have hm1 := multipliable_one_sub_mul_pow a hq
  have hm2 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) :=
    (multipliable_one_sub_mul_pow q hq).congr fun n ↦ by rw [← pow_succ']
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [QSeries.qPochhammerInf_eq_tprod a hq, QSeries.qPochhammerInf_self_eq_tprod hq,
    ← hm1.tprod_div₀ hm2 hne]

private lemma tprod_one_add_odd_div_even {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x : 𝕜} (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 + x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) =
      TauCeti.qPochhammerInf (-x) (x ^ 2) / TauCeti.qPochhammerInf (x ^ 2) (x ^ 2) := by
  rw [qPochhammerInf_div_self_eq_tprod (-x) (norm_sq_lt_one hx)]
  exact tprod_congr fun n ↦ by rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ', ← pow_mul]

private lemma tprod_one_sub_odd_div_even {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x : 𝕜} (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) =
      TauCeti.qPochhammerInf x (x ^ 2) / TauCeti.qPochhammerInf (x ^ 2) (x ^ 2) := by
  rw [qPochhammerInf_div_self_eq_tprod x (norm_sq_lt_one hx)]
  exact tprod_congr fun n ↦ by rw [← pow_mul, ← pow_succ', ← pow_mul]

private lemma qPochhammerInf_triple_eq_tprod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf q q =
      ∏' n : ℕ, (1 - a * q ^ n) * (1 - b * q ^ n) * (1 - q ^ (n + 1)) := by
  have hm1 := multipliable_one_sub_mul_pow a hq
  have hm2 := multipliable_one_sub_mul_pow b hq
  have hm3 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) :=
    (multipliable_one_sub_mul_pow q hq).congr fun n ↦ by rw [← pow_succ']
  rw [QSeries.qPochhammerInf_eq_tprod a hq, QSeries.qPochhammerInf_eq_tprod b hq,
    QSeries.qPochhammerInf_self_eq_tprod hq, ← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]

/-- Repaired infinite-product form of Theorem 1.2(2) for `bivariateGenFun 2 2 y x`, matching
`\eqref{eq:Lambda22-bi-gf}` with both products outside the addition and $(1 - x^{2n-1})$ on the
second summand. -/
theorem bivariateGenFun_two_two_eq_tprod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {y x : 𝕜} (hy : y ≠ 0) (hx : ‖x‖ < 1) :
    bivariateGenFun 2 2 y x =
      2⁻¹ *
        ((∏' n : ℕ, (1 + x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) *
            (∏' n : ℕ, (1 + y * x ^ (2 * n)) * (1 + y⁻¹ * x ^ (2 * n + 2)) *
              (1 - x ^ (2 * (n + 1)))) +
          (∏' n : ℕ, (1 - x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) *
            (∏' n : ℕ, (1 - y * x ^ (2 * n)) * (1 - y⁻¹ * x ^ (2 * n + 2)) *
              (1 - x ^ (2 * (n + 1))))) := by
  have hx2 := norm_sq_lt_one hx
  have h3 := qPochhammerInf_triple_eq_tprod (-y) (-y⁻¹ * x ^ 2) hx2
  have h4 := qPochhammerInf_triple_eq_tprod y (y⁻¹ * x ^ 2) hx2
  have hc3 : (∏' n : ℕ, (1 - -y * (x ^ 2) ^ n) * (1 - -y⁻¹ * x ^ 2 * (x ^ 2) ^ n) *
        (1 - (x ^ 2) ^ (n + 1))) =
      ∏' n : ℕ, (1 + y * x ^ (2 * n)) * (1 + y⁻¹ * x ^ (2 * n + 2)) * (1 - x ^ (2 * (n + 1))) :=
    tprod_congr fun n ↦ by
      rw [← pow_mul, ← pow_mul, neg_mul, sub_neg_eq_add, neg_mul, neg_mul, sub_neg_eq_add,
        mul_assoc (y⁻¹), ← pow_add, add_comm 2 (2 * n)]
  have hc4 : (∏' n : ℕ, (1 - y * (x ^ 2) ^ n) * (1 - y⁻¹ * x ^ 2 * (x ^ 2) ^ n) *
        (1 - (x ^ 2) ^ (n + 1))) =
      ∏' n : ℕ, (1 - y * x ^ (2 * n)) * (1 - y⁻¹ * x ^ (2 * n + 2)) * (1 - x ^ (2 * (n + 1))) :=
    tprod_congr fun n ↦ by
      rw [← pow_mul, ← pow_mul, mul_assoc (y⁻¹), ← pow_add, add_comm 2 (2 * n)]
  rw [bivariateGenFun_two_two_eq_qPochhammerInf hy hx, tprod_one_add_odd_div_even hx,
    tprod_one_sub_odd_div_even hx, ← hc3, ← hc4, ← h3, ← h4]
  ring

/-- Repaired Theorem 1.2(2) stated directly on `etLambdaSet 2 2 n`. -/
theorem thm_one_two_two_etLambdaSet {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {y x : 𝕜} (hy : y ≠ 0) (hx : ‖x‖ < 1) :
    (∑' n : ℕ, (∑ mu ∈ etLambdaSet 2 2 n, y ^ twoResidue (arikiShift 2 2) mu) * x ^ n) =
      2⁻¹ *
        ((∏' n : ℕ, (1 + x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) *
            (∏' n : ℕ, (1 + y * x ^ (2 * n)) * (1 + y⁻¹ * x ^ (2 * n + 2)) *
              (1 - x ^ (2 * (n + 1)))) +
          (∏' n : ℕ, (1 - x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) *
            (∏' n : ℕ, (1 - y * x ^ (2 * n)) * (1 - y⁻¹ * x ^ (2 * n + 2)) *
              (1 - x ^ (2 * (n + 1))))) := by
  have hsum : ∀ n : ℕ, (∑ mu ∈ etLambdaSet 2 2 n, y ^ twoResidue (arikiShift 2 2) mu) =
      ∑ pi ∈ lambdaSet 2 2 n, y ^ twoResidue (arikiShift 2 2) pi := fun n ↦ by
    rw [← map_conjMulti_etLambdaSet 2 2 n, Finset.sum_map]
    exact Finset.sum_congr rfl fun mu _ ↦ by simp
  simp_rw [hsum]; rw [← bivariateGenFun_eq_tsum_size 2 2 hy hx]
  exact bivariateGenFun_two_two_eq_tprod hy hx

/-- Repaired fixed-residue generating function for $\Lambda_\omega^{2,2}$ (Corollary 1.3(2)) in
$q$-Pochhammer form. -/
theorem residueGenFun_two_two_eq_qPochhammerInf {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 2 2 ω q =
      q ^ (ω ^ 2 - ω).toNat *
        (TauCeti.qPochhammerInf (-q) (q ^ 2) + (-1 : 𝕜) ^ ω * TauCeti.qPochhammerInf q (q ^ 2)) /
        (2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hadd := (residueGenFun_two_two_add_one_sub ω hq).trans (auxIPlus_add_one_sub ω hq)
  have hsub := (residueGenFun_two_two_sub_one_sub ω hq).trans (auxIMinus_sub_one_sub ω hq)
  apply mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0)
  calc (2 : 𝕜) * residueGenFun 2 2 ω q
      = (residueGenFun 2 2 ω q + residueGenFun 2 2 (1 - ω) q) +
          (residueGenFun 2 2 ω q - residueGenFun 2 2 (1 - ω) q) := by ring
    _ = _ := by rw [hadd, hsub]; field_simp [two_ne_zero]

/-- Repaired fixed-residue generating function for $\Lambda_\omega^{2,2}$ (Corollary 1.3(2)) in
infinite-product form. -/
theorem residueGenFun_two_two_eq_tprod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] (ω : ℤ) {x : 𝕜} (hx : ‖x‖ < 1) :
    residueGenFun 2 2 ω x =
      2⁻¹ * x ^ (ω ^ 2 - ω).toNat *
        ((∏' n : ℕ, (1 + x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) +
          (-1 : 𝕜) ^ ω * ∏' n : ℕ, (1 - x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) := by
  rw [residueGenFun_two_two_eq_qPochhammerInf ω hx, tprod_one_add_odd_div_even hx,
    tprod_one_sub_odd_div_even hx]
  ring

/-- Repaired Corollary 1.3(2) stated directly on `etLambdaResidueSet 2 2 ω n`. -/
theorem coro_one_three_two_etLambdaResidueSet {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] (ω : ℤ) {x : 𝕜} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((etLambdaResidueSet 2 2 ω n).card : 𝕜) * x ^ n) =
      2⁻¹ * x ^ (ω ^ 2 - ω).toNat *
        ((∏' n : ℕ, (1 + x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) +
          (-1 : 𝕜) ^ ω * ∏' n : ℕ, (1 - x ^ (2 * n + 1)) / (1 - x ^ (2 * (n + 1)))) := by
  simp_rw [card_etLambdaResidueSet_eq 2 2 ω]; rw [← residueGenFun_def 2 2 ω x]
  exact residueGenFun_two_two_eq_tprod ω hx

/-! #### Corollary 4.2 and Total Univariate Generating Function `\eqref{q_2(1)}` -/

/-- Corollary 4.2 (`main.tex:795–799`): summing the coefficients of $x^0$ and $x^1$ in
`\eqref{eq:Lambda22-bi-gf}` yields a double-sum $q$-hypergeometric identity for
$(-q; q^2)_\infty / (q^2; q^2)_\infty$. -/
theorem bivariateGenFun_two_two_coeff_zero_add_one_identity {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2)) +
        (∑' p : ℕ × ℕ, q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.1 + 2 * p.2 + 2) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2 + 1) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.2 + 1))) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hQ := norm_sq_lt_one hq
  have hQ_ne : ∀ n : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := fun n ↦
    QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hQ
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ) n
  have h0 : auxIPlus 0 q =
      ∑' p : ℕ × ℕ, q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2 *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2) := by
    rw [auxIPlus_def]
    have hinj : Function.Injective (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))) := fun _ _ h ↦
      Prod.ext (Nat.cast_injective (Prod.mk.inj h).1) (Nat.cast_injective (Prod.mk.inj h).2)
    rw [← hinj.tsum_eq fun p hp ↦ by
      by_contra hnot; apply hp; dsimp only
      by_cases h1 : p.1 < 0
      · rw [qBinomInt_of_neg_right _ h1, mul_zero]
      · have hlt : p.2 < 0 := by
          by_contra h2; apply hnot
          exact ⟨(p.1.toNat, p.2.toNat), Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
        rw [qBinomInt_of_lt _ (by omega : p.1 + p.2 < p.1), mul_zero]]
    refine tsum_congr fun ⟨r, s⟩ ↦ ?_
    have hto1 : ((r : ℤ) ^ 2 + (s : ℤ) ^ 2 + 2 * (s : ℤ) + 0).toNat = r ^ 2 + s ^ 2 + 2 * s := by
      have : ((r ^ 2 + s ^ 2 + 2 * s : ℕ) : ℤ) = (r : ℤ) ^ 2 + (s : ℤ) ^ 2 + 2 * (s : ℤ) + 0 := by
        push_cast; ring
      omega
    rw [hto1, show ((r : ℤ) + (s : ℤ)).toNat = r + s by omega, sub_zero,
      show (r : ℤ) + (s : ℤ) = ((r + s : ℕ) : ℤ) by push_cast; ring, qBinomInt_natCast,
      QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hQ (Nat.le_add_right r s),
      Nat.add_sub_cancel_left]
    field_simp [hQ_ne (r + s), hQ_ne r, hQ_ne s]
  have h1 : auxIPlus 1 q =
      ∑' p : ℕ × ℕ, q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.1 + 2 * p.2 + 2) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2 + 1) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2 *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.2 + 1)) := by
    rw [auxIPlus_def]
    have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (((p.1 + 1 : ℕ) : ℤ), (p.2 : ℤ))) := fun _ _ h ↦
      Prod.ext (Nat.succ_injective (Nat.cast_injective (Prod.mk.inj h).1))
        (Nat.cast_injective (Prod.mk.inj h).2)
    rw [← hinj.tsum_eq fun p hp ↦ by
      by_contra hnot; apply hp; dsimp only
      by_cases h3 : p.1 - 1 < 0
      · rw [qBinomInt_of_neg_right _ h3, mul_zero, zero_mul]
      · have hlt : p.2 < 0 := by
          by_contra h2; apply hnot
          exact ⟨((p.1 - 1).toNat, p.2.toNat), Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
        rw [qBinomInt_of_lt _ (by omega : p.1 + p.2 < p.1), mul_zero]]
    refine tsum_congr fun ⟨r, s⟩ ↦ ?_
    have hto1 : (((r + 1 : ℕ) : ℤ) ^ 2 + (s : ℤ) ^ 2 + 2 * (s : ℤ) + 1).toNat =
        r ^ 2 + s ^ 2 + 2 * r + 2 * s + 2 := by
      have : ((r ^ 2 + s ^ 2 + 2 * r + 2 * s + 2 : ℕ) : ℤ) =
          ((r + 1 : ℕ) : ℤ) ^ 2 + (s : ℤ) ^ 2 + 2 * (s : ℤ) + 1 := by push_cast; ring
      omega
    rw [hto1, show (((r + 1 : ℕ) : ℤ) + (s : ℤ)).toNat = r + s + 1 by omega,
      show ((r + 1 : ℕ) : ℤ) + (s : ℤ) = ((r + s + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; ring, qBinomInt_natCast,
      qBinomInt_natCast,
      QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hQ (show r ≤ r + s + 1 by omega),
      QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hQ (show r + 1 ≤ r + s + 1 by omega),
      show r + s + 1 - r = s + 1 by omega, show r + s + 1 - (r + 1) = s by omega]
    field_simp [hQ_ne (r + s + 1), hQ_ne r, hQ_ne (r + 1), hQ_ne s, hQ_ne (s + 1)]
  rw [← h0, ← h1]; simpa using auxIPlus_add_one_sub 0 hq

/-- Total univariate generating function `\eqref{q_2(1)}` for $\Lambda^{2,2}$:
$\sum_{n \ge 0} |\Lambda^{2,2}(n)| q^n = (-q; q)_\infty (-q^2; q^2)_\infty$. -/
theorem tsum_card_lambdaSet_two_two_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((lambdaSet 2 2 n).card : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
  have hQ := norm_sq_lt_one hq
  have hQQ_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have h1 := bivariateGenFun_two_two_eq_qPochhammerInf (x := (1 : 𝕜)) one_ne_zero hq
  rw [bivariateGenFun_eq_tsum_size 2 2 one_ne_zero hq] at h1
  simp only [one_zpow, Finset.sum_const, nsmul_eq_mul, mul_one, inv_one, one_mul,
    TauCeti.qPochhammerInf_one_left, mul_zero, zero_mul, zero_div, add_zero] at h1
  have hneg1 : TauCeti.qPochhammerInf (-1 : 𝕜) (q ^ 2) =
      2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    simpa [sub_neg_eq_add, one_add_one_eq_two, neg_one_mul] using
      TauCeti.qPochhammerInf_eq_mul_shift hQ (-1 : 𝕜)
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -q ^ 2 by ring] at hev
  rw [h1, hneg1, hev, neg_one_mul]; field_simp [two_ne_zero, hQQ_ne]

/-- Total univariate generating function `\eqref{q_2(1)}` stated directly on `etLambdaSet 2 2 n`. -/
theorem tsum_card_etLambdaSet_two_two_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((etLambdaSet 2 2 n).card : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
  simp_rw [card_etLambdaSet_eq 2 2]; exact tsum_card_lambdaSet_two_two_eq hq

/-! #### Errata Counterexamples (`\eqref{eq:1.3}` and `\eqref{number2}` / `\eqref{coro-number2}`) -/

private lemma qPochhammerInf_neg_ge_one {a t : ℝ} (ha : a ≤ 0) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 ≤ TauCeti.qPochhammerInf a t := by
  have htn : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  refine ge_of_tendsto (TauCeti.tendsto_qPochhammer htn a) (Filter.Eventually.of_forall fun n ↦ ?_)
  induction n with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have : a * t ^ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (pow_nonneg ht0 m)
    exact le_trans ih (le_mul_of_one_le_right (by linarith) (by linarith))

private lemma qPochhammerInf_quarter_ge_two_thirds :
    (2 / 3 : ℝ) ≤ TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) := by
  have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1)) ≤ 1 / 3 := fun n ↦ by
    have hg := geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) n
    have hpos : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    have hsum : (∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1)) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [hsum, hg, show (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ n - 1) / (1 / 4 - 1)) =
      (1 - (1 / 4 : ℝ) ^ n) / 3 by ring]; linarith
  have hbound : ∀ n : ℕ, 1 - (∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1)) ≤
      TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ, Finset.sum_range_succ, ← pow_succ']
      have : 0 ≤ (1 / 4 : ℝ) ^ (m + 1) := by positivity
      have : (1 / 4 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : 0 ≤ ∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ (k + 1) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have : 0 ≤ TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) m := by linarith [hgeom m]
      nlinarith
  exact ge_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num : ‖(1 / 4 : ℝ)‖ < 1) (1 / 4))
    (Filter.Eventually.of_forall fun n ↦ by linarith [hbound n, hgeom n])

/-- Concrete counterexample on $\mathbb{R}$ at $y = 1$ and $x = 1/2$ to the literal printed product
in Theorem 1.2 `\eqref{eq:1.3}` (`main.tex:222–224`): the second infinite product fails to be
`Multipliable` (its factors tend to $2 \ne 1$) and the evaluated RHS disagrees with the LHS. -/
theorem thm_one_two_two_literal_false :
    let f : ℕ → ℝ := fun n ↦
      ((1 + (1 : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) * (1 + (1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (2 * (n + 1))) +
        (1 - (1 : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) * (1 - (1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (2 * (n + 1)))) *
        (1 - (1 / 2 : ℝ) ^ (2 * (n + 1)))
    ¬ Multipliable f ∧
      (∑' n : ℕ, (∑ mu ∈ etLambdaSet 2 2 n, (1 : ℝ) ^ twoResidue (arikiShift 2 2) mu) *
          (1 / 2 : ℝ) ^ n) ≠
        2⁻¹ * (∏' n : ℕ, (1 + (1 / 2 : ℝ) ^ (2 * n + 1)) / (1 - (1 / 2 : ℝ) ^ (2 * (n + 1)))) *
          (∏' n : ℕ, f n) := by
  intro f
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds 2) := by
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n)) Filter.atTop (nhds 0) :=
      ht0.congr fun n ↦ by rw [pow_mul]; norm_num
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * (n + 1))) Filter.atTop (nhds 0) := by
      have hmul := ht0.const_mul (1 / 4 : ℝ)
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ by rw [pow_mul, pow_succ']; norm_num
    have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have h2 := (((h1.add (ht1.const_mul (1 : ℝ))).mul
      (h1.add (ht2.const_mul (1 : ℝ)⁻¹))).add
      ((h1.sub (ht1.const_mul (1 : ℝ))).mul
        (h1.sub (ht2.const_mul (1 : ℝ)⁻¹)))).mul (h1.sub ht2)
    have hval : (((1 : ℝ) + 1 * 0) * (1 + (1 : ℝ)⁻¹ * 0) +
        (1 - 1 * 0) * (1 - (1 : ℝ)⁻¹ * 0)) * (1 - 0) = 2 := by norm_num
    exact hval ▸ h2
  have hnot : ¬ Multipliable f := fun hm ↦ by
    have hprod := hm.tendsto_prod_tprod_nat
    have hshift : Filter.Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), f i)
        Filter.atTop (nhds (∏' i, f i)) :=
      hprod.comp (Filter.tendsto_add_atTop_nat 1)
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (∏ i ∈ Finset.range (n + 1), f i) /
        (∏ i ∈ Finset.range n, f i)) Filter.atTop (nhds 1) := by
      have hne0 : ∏' i, f i ≠ 0 := by
        have hpos : ∀ i : ℕ, 1 < f i := fun i ↦ by
          have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * i) := by positivity
          have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * (i + 1)) := by positivity
          have h3 : (1 / 2 : ℝ) ^ (2 * (i + 1)) ≤ 1 / 4 := by
            rw [pow_mul, pow_succ']
            have : (1 / 4 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          have : (1 + (1 : ℝ) * (1 / 2 : ℝ) ^ (2 * i)) *
                (1 + (1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (2 * (i + 1))) +
              (1 - (1 : ℝ) * (1 / 2 : ℝ) ^ (2 * i)) *
                (1 - (1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (2 * (i + 1))) =
              2 + 2 * (1 / 2 : ℝ) ^ (2 * i) * (1 / 2 : ℝ) ^ (2 * (i + 1)) := by ring
          dsimp only [f]; rw [this]
          have hmul_pos : 0 ≤ 2 * (1 / 2 : ℝ) ^ (2 * i) * (1 / 2 : ℝ) ^ (2 * (i + 1)) := by
            positivity
          nlinarith
        have hge1 : 1 ≤ ∏' i, f i :=
          ge_of_tendsto hprod <| Filter.Eventually.of_forall fun n : ℕ ↦ by
            induction n with
            | zero => simp
            | succ k ih =>
              rw [Finset.prod_range_succ]
              exact one_le_mul_of_one_le_of_one_le ih (hpos k).le
        exact (lt_of_lt_of_le zero_lt_one hge1).ne'
      have hdiv' := hshift.div hprod hne0
      rw [div_self hne0] at hdiv'
      exact hdiv'
    have hlim1 : Filter.Tendsto f Filter.atTop (nhds 1) :=
      hdiv.congr fun n ↦ by
        have hne : (∏ i ∈ Finset.range n, f i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
            have hlt : 1 < f i := by
              have h3 : (1 / 2 : ℝ) ^ (2 * (i + 1)) ≤ 1 / 4 := by
                rw [pow_mul, pow_succ']
                have : (1 / 4 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                linarith
              have : (1 + (1 : ℝ) * (1 / 2 : ℝ) ^ (2 * i)) *
                    (1 + (1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (2 * (i + 1))) +
                  (1 - (1 : ℝ) * (1 / 2 : ℝ) ^ (2 * i)) *
                    (1 - (1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (2 * (i + 1))) =
                  2 + 2 * (1 / 2 : ℝ) ^ (2 * i) * (1 / 2 : ℝ) ^ (2 * (i + 1)) := by ring
              dsimp only [f]; rw [this]
              have : 0 ≤ 2 * (1 / 2 : ℝ) ^ (2 * i) * (1 / 2 : ℝ) ^ (2 * (i + 1)) := by positivity
              nlinarith
            linarith
        change (∏ i ∈ Finset.range (n + 1), f i) / (∏ i ∈ Finset.range n, f i) = f n
        rw [Finset.prod_range_succ, mul_div_cancel_left₀ _ hne]
    have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique hf_lim hlim1
    norm_num at h21
  refine ⟨hnot, fun hEq ↦ ?_⟩
  rw [tprod_eq_one_of_not_multipliable hnot, mul_one,
    tprod_one_add_odd_div_even (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
    show -(1 / 2 : ℝ) = -1 / 2 by ring, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hEq
  have hLHS : (∑' n : ℕ, (∑ mu ∈ etLambdaSet 2 2 n, (1 : ℝ) ^ twoResidue (arikiShift 2 2) mu) *
        (1 / 2 : ℝ) ^ n) =
      TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) *
        TauCeti.qPochhammerInf (-1 / 4 : ℝ) (1 / 4) ^ 2 := by
    have h1 := tsum_card_etLambdaSet_two_two_eq (𝕜 := ℝ) (q := 1 / 2) (by norm_num)
    have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (-1 / 2 : ℝ)
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    simp only [one_zpow, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(1 / 2 : ℝ) ^ 2 = -1 / 4 by norm_num,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, hev,
      show (-1 / 2 : ℝ) * (1 / 2) = -1 / 4 by norm_num, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    ring
  rw [hLHS] at hEq
  have hpos_neg_half : 0 < TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) := by
    linarith [qPochhammerInf_neg_ge_one (a := (-1 / 2 : ℝ)) (t := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)]
  have hneg_q : (5 / 4 : ℝ) ≤ TauCeti.qPochhammerInf (-1 / 4 : ℝ) (1 / 4) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift (by norm_num : ‖(1 / 4 : ℝ)‖ < 1) (-1 / 4 : ℝ)]
    linarith [qPochhammerInf_neg_ge_one (a := (-1 / 4 : ℝ) * (1 / 4)) (t := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)]
  have hq_ge := qPochhammerInf_quarter_ge_two_thirds
  have hcancel : TauCeti.qPochhammerInf (-1 / 4 : ℝ) (1 / 4) ^ 2 =
      2⁻¹ / TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) := by
    apply mul_left_cancel₀ hpos_neg_half.ne'
    linarith [show 2⁻¹ * (TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) /
        TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)) =
      TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) *
        (2⁻¹ / TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)) by ring]
  have hlt : 2⁻¹ / TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith

/-- Concrete counterexample on $\mathbb{R}$ at $q = 1 / 2$ showing that for every $\omega \in
\mathbb{Z}$, the literal printed Corollary 1.3(2) (`\eqref{number2}` at `main.tex:242` and
`\eqref{coro-number2}` at `main.tex:1148`) disagrees with `residueGenFun 2 2 ω (1 / 2 : ℝ)` and
with the `etLambdaResidueSet` product form. -/
theorem coro_one_three_two_literal_false (ω : ℤ) :
    residueGenFun 2 2 ω (1 / 2 : ℝ) ≠
        (1 / 2 : ℝ) ^ (ω ^ 2 - ω).toNat * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) /
          TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) ∧
      (∑' n : ℕ, ((etLambdaResidueSet 2 2 ω n).card : ℝ) * (1 / 2 : ℝ) ^ n) ≠
        (1 / 2 : ℝ) ^ (ω ^ 2 - ω).toNat *
          ∏' n : ℕ, (1 + (1 / 2 : ℝ) ^ (2 * n + 1)) / (1 - (1 / 2 : ℝ) ^ (2 * (n + 1))) := by
  have hmain : residueGenFun 2 2 ω (1 / 2 : ℝ) ≠
      (1 / 2 : ℝ) ^ (ω ^ 2 - ω).toNat * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) /
        TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) := fun hEq ↦ by
    rw [residueGenFun_two_two_eq_qPochhammerInf ω (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
      show -(1 / 2 : ℝ) = -1 / 2 by ring, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hEq
    have hpow_ne : (1 / 2 : ℝ) ^ (ω ^ 2 - ω).toNat ≠ 0 := by positivity
    have hden_ne : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)
    have hstep : TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) +
          (-1 : ℝ) ^ ω * TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4) =
        2 * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) := by
      have hmul := congrArg (fun z : ℝ ↦ z * (2 * TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4))) hEq
      rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hden_ne),
        show (1 / 2 : ℝ) ^ (ω ^ 2 - ω).toNat * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) /
            TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) *
            (2 * TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)) =
          (1 / 2 : ℝ) ^ (ω ^ 2 - ω).toNat * (2 * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4)) by
          field_simp [hden_ne]] at hmul
      exact mul_left_cancel₀ hpow_ne hmul
    have hneg_ge : (3 / 2 : ℝ) ≤ TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift (by norm_num : ‖(1 / 4 : ℝ)‖ < 1) (-1 / 2 : ℝ)]
      linarith [qPochhammerInf_neg_ge_one (a := (-1 / 2 : ℝ) * (1 / 4)) (t := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)]
    have hpos_le : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4) ≤ 1 / 2 := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift (by norm_num : ‖(1 / 4 : ℝ)‖ < 1) (1 / 2 : ℝ)]
      have htail : TauCeti.qPochhammerInf ((1 / 2 : ℝ) * (1 / 4)) (1 / 4) ≤ 1 :=
        le_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num : ‖(1 / 4 : ℝ)‖ < 1) _)
          (Filter.Eventually.of_forall fun n ↦
            qPochhammer_real_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) n)
      linarith
    have hpos_gt : 0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4) :=
      qPochhammerInf_real_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases Int.even_or_odd ω with hev | hodd
    · rw [neg_one_zpow_even hev, one_mul] at hstep; linarith
    · rw [neg_one_zpow_odd hodd, neg_one_mul] at hstep; linarith
  refine ⟨hmain, fun hEq ↦ hmain ?_⟩
  simp_rw [card_etLambdaResidueSet_eq 2 2 ω] at hEq
  rw [← residueGenFun_def 2 2 ω (1 / 2 : ℝ),
    tprod_one_add_odd_div_even (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
    show -(1 / 2 : ℝ) = -1 / 2 by ring, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
    ← mul_div_assoc] at hEq
  exact hEq

/-! #### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `bivariateGenFun 2 2` over $\mathbb{R}$ at $x = 1$ and $q = 1 / 2$. -/
theorem bivariateGenFun_two_two_witness :
    bivariateGenFun 2 2 (1 : ℝ) (1 / 2) =
        TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 2) *
          TauCeti.qPochhammerInf (-1 / 4 : ℝ) (1 / 4) ∧
      bivariateGenFun 2 2 (1 : ℝ) (1 / 2) ≠ 0 := by
  have heq : bivariateGenFun 2 2 (1 : ℝ) (1 / 2) =
      TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 2) *
        TauCeti.qPochhammerInf (-1 / 4 : ℝ) (1 / 4) := by
    rw [bivariateGenFun_eq_tsum_size 2 2 one_ne_zero (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
    simp only [one_zpow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h := tsum_card_lambdaSet_two_two_eq (𝕜 := ℝ) (q := 1 / 2) (by norm_num)
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(1 / 2 : ℝ) ^ 2 = -1 / 4 by norm_num,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h
    exact h
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 := qPochhammerInf_neg_ge_one (a := (-1 / 2 : ℝ)) (t := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := qPochhammerInf_neg_ge_one (a := (-1 / 4 : ℝ)) (t := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  nlinarith

/-- Concrete membership witness in `etLambdaResidueSet 2 2 1 1`: the bipartition $(\emptyset, (1))$
has size $1$, is $(2, (0, 0))$-restricted, and has $2$-residue $1$. -/
theorem etLambdaResidueSet_two_two_witness :
    let pi : MultiPartition 2 := ![⊥, staircaseDiagram 1]
    pi ∈ etLambdaResidueSet 2 2 1 1 ∧ 0 < (etLambdaResidueSet 2 2 1 1).card := by
  intro pi
  have hst : (staircaseDiagram 1).transpose = staircaseDiagram 1 := by
    ext ⟨r, c⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
      Prod.fst_swap, Prod.snd_swap, rowLen_staircaseDiagram, rowLen_staircaseDiagram]
    omega
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext ⟨r, c⟩; simp
  have hconj : conjMulti pi = pi := by
    funext s; rw [conjMulti_apply]; fin_cases s <;> simp [pi, hbot, hst]
  have hlam : pi ∈ lambdaResidueSet 2 2 1 1 := by
    rw [mem_lambdaResidueSet, mem_lambdaSet, MultiPartition.size_def, Fin.sum_univ_two,
      isStrictMultiRestricted_arikiShift_iff]
    refine ⟨⟨by simp [pi], ⟨fun s ↦ ?_, fun i hi ↦ ?_⟩⟩, ?_⟩
    · fin_cases s
      · exact isStrictDiagram_bot
      · change IsStrictDiagram (staircaseDiagram 1)
        rw [isStrictDiagram_iff, diagLength_staircaseDiagram]
        intro j hj; simp [rowLen_staircaseDiagram]; omega
    · fin_cases i
      · simp [pi, YoungDiagram.rowLen_bot]
      · exact absurd hi (by decide)
    · rw [twoResidue_eq_sum_singleTwoResidue, Fin.sum_univ_two, arikiShift_apply, arikiShift_apply]
      norm_num [pi, singleTwoResidue_eq_sum_rows, diagLength_staircaseDiagram,
        rowLen_staircaseDiagram]
  have het : pi ∈ etLambdaResidueSet 2 2 1 1 := by
    rw [← map_conjMulti_etLambdaResidueSet 2 2 1 1, Finset.mem_map_equiv, conjMulti_symm, hconj]
      at hlam
    exact hlam
  exact ⟨het, Finset.card_pos.mpr ⟨pi, het⟩⟩

end Papers.arxiv_2209_07713

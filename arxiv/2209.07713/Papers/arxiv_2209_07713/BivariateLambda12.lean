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
public import Papers.arxiv_2209_07713.AuxSeriesH
public import Papers.arxiv_2209_07713.AuxSeriesHRelations
public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.RestrictedBipartitions

/-!
# Bivariate and Fixed-Residue Generating Functions for $\Lambda^{1,2}$

This module formalizes Section 4.1, Theorem 1.2(1), Corollary 1.3(1), Corollary 4.1, and the
univariate specialization for $\Lambda^{1,2}$ from Chern--Li--Stanton--Xue--Yee
(`arXiv:2209.07713`) under standard Lean axioms, building on `AuxSeriesH` and
`AuxSeriesHRelations`.

## Main declarations

- `bivariateGenFun_one_two_add_inv_eval`, `bivariateGenFun_one_two_sub_inv_eq_zero`,
  `bivariateGenFun_one_two_eq_qPochhammerInf`, `bivariateGenFun_one_two_eq_tprod`,
  `thm_one_two_one_etLambdaSet`: closed-form $q$-Pochhammer and infinite-product evaluations of
  the bivariate generating function for $\Lambda^{1,2}$ (Theorem 1.2(1)).
- `residueGenFun_one_two_eq_qPochhammerInf`, `residueGenFun_one_two_eq_tprod`,
  `coro_one_three_one_etLambdaResidueSet`: fixed-residue generating function for
  $\Lambda^{1,2}_\omega$ (Corollary 1.3(1)).
- `bivariateGenFun_one_two_coeff_zero_identity`: the $\omega = 0$ double-sum $q$-Pochhammer
  identity (Corollary 4.1).
- `tsum_card_lambdaSet_one_two_eq`, `tsum_card_etLambdaSet_one_two_eq`: the total univariate
  generating function $\sum_{n \ge 0} |\Lambda^{1,2}(n)| q^n = (-q; q)_\infty (-q; q^2)_\infty$.
- `bivariateGenFun_one_two_witness`, `etLambdaResidueSet_one_two_witness`: non-vacuity witnesses.

## Source correspondence

- `main.tex` lines 208–244 (`\label{thm:1.2}`, `\eqref{eq:1.2}`, `\eqref{number1}`) and Section
  4 / Section 4.1 (`lines 765–1022`).
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

private lemma norm_pow_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ}
    (hk : 0 < k) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk.ne'

/-! ### 4. Main Theorems for $\Lambda^{1,2}$ (Theorem 1.2(1), Corollary 1.3(1), Corollary 4.1) -/

private lemma tsum_zpow_mul_pow_sq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    (∑' ω : ℤ, x ^ ω * q ^ (ω ^ 2).toNat) =
      TauCeti.qPochhammerInf (-x * q) (q ^ 2) *
        TauCeti.qPochhammerInf (-x⁻¹ * q) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℤ)]
    · simp [TauCeti.qPochhammerInf_zero_right]
    · intro ω hω
      have hpos : (ω ^ 2).toNat ≠ 0 := by have := sq_pos_of_ne_zero hω; omega
      simp [zero_pow hpos]
  · have hQ : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq (by decide)
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos (q := q ^ 2) (z := x * q) hQ
      (mul_ne_zero hx hq0)
    rw [show -(q ^ 2) / (x * q) = -x⁻¹ * q by field_simp [hx, hq0]] at hjtp
    have hterm : ∀ ω : ℤ, x ^ ω * q ^ (ω ^ 2).toNat =
        (q ^ 2) ^ (ω * (ω - 1) / 2) * (x * q) ^ ω := fun ω ↦ by
      have hexp : ω ^ 2 = ω * (ω - 1) + ω := by ring
      have hqpart : q ^ (ω ^ 2).toNat = q ^ (ω * (ω - 1)) * q ^ ω := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg ω), ← zpow_add₀ hq0, ← hexp]
      have hq2 : (q ^ 2) ^ (ω * (ω - 1) / 2) = q ^ (ω * (ω - 1)) := by
        rw [show (q ^ 2 : 𝕜) = q ^ (2 : ℤ) by simp, ← zpow_mul,
          Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self ω))]
      rw [hqpart, hq2, mul_zpow]
      ring
    simp_rw [hterm]
    rw [hjtp, neg_mul x q, mul_rotate]

/-- Closed-form evaluation `\eqref{eq:G1-sum}` of $G_1(x) + G_1(x^{-1})$. -/
theorem bivariateGenFun_one_two_add_inv_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 1 2 x q + bivariateGenFun 1 2 x⁻¹ q =
      2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf (-x * q) (q ^ 2) *
          TauCeti.qPochhammerInf (-x⁻¹ * q) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hHp1 := summable_zpow_mul_auxHPlus hx hq
  have hHp2 : Summable fun ω : ℤ ↦ x ^ (-ω) * auxHPlus ω q :=
    (summable_zpow_mul_auxHPlus (inv_ne_zero hx) hq).congr fun ω ↦ by rw [inv_zpow, zpow_neg]
  have hHpNeg : Summable fun ω : ℤ ↦ x ^ ω * auxHPlus (-ω) q :=
    (hHp2.comp_injective neg_injective).congr fun ω ↦ by simp
  calc bivariateGenFun 1 2 x q + bivariateGenFun 1 2 x⁻¹ q
      = (∑' ω : ℤ, x ^ ω * auxHPlus ω q) + ∑' ω : ℤ, x ^ (-ω) * auxHPlus ω q := by
        rw [bivariateGenFun_one_two_add_inv hx hq, ← hHp1.tsum_add hHp2]
        exact tsum_congr fun _ ↦ by ring
    _ = (∑' ω : ℤ, x ^ ω * auxHPlus ω q) + ∑' ω : ℤ, x ^ ω * auxHPlus (-ω) q := by
        congr 1; rw [← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun ω ↦ by simp
    _ = ∑' ω : ℤ, x ^ ω * (auxHPlus ω q + auxHPlus (-ω) q) := by
        rw [← hHp1.tsum_add hHpNeg]; exact tsum_congr fun _ ↦ by ring
    _ = (2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          ∑' ω : ℤ, x ^ ω * q ^ (ω ^ 2).toNat := by
        rw [← tsum_mul_left]; exact tsum_congr fun ω ↦ by rw [auxHPlus_add_neg ω hq]; ring
    _ = _ := by rw [tsum_zpow_mul_pow_sq hx hq]; ring

/-- Symmetry identity `\eqref{eq:G1-diff}`: $G_1(x) - G_1(x^{-1}) = 0$. -/
theorem bivariateGenFun_one_two_sub_inv_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 1 2 x q - bivariateGenFun 1 2 x⁻¹ q = 0 := by
  have hHm1 := summable_zpow_mul_auxHMinus hx hq
  have hHm2 : Summable fun ω : ℤ ↦ x ^ (-ω) * auxHMinus ω q :=
    (summable_zpow_mul_auxHMinus (inv_ne_zero hx) hq).congr fun ω ↦ by rw [inv_zpow, zpow_neg]
  have hHmNeg : Summable fun ω : ℤ ↦ x ^ ω * auxHMinus (-ω) q :=
    (hHm2.comp_injective neg_injective).congr fun ω ↦ by simp
  calc bivariateGenFun 1 2 x q - bivariateGenFun 1 2 x⁻¹ q
      = (∑' ω : ℤ, x ^ (-ω) * auxHMinus ω q) - ∑' ω : ℤ, x ^ ω * auxHMinus ω q := by
        rw [bivariateGenFun_one_two_sub_inv hx hq, ← hHm2.tsum_sub hHm1]
        exact tsum_congr fun _ ↦ by ring
    _ = (∑' ω : ℤ, x ^ ω * auxHMinus (-ω) q) - ∑' ω : ℤ, x ^ ω * auxHMinus ω q := by
        congr 1; rw [← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun ω ↦ by simp
    _ = ∑' ω : ℤ, x ^ ω * (auxHMinus (-ω) q - auxHMinus ω q) := by
        rw [← hHmNeg.tsum_sub hHm1]; exact tsum_congr fun _ ↦ by ring
    _ = 0 := by simp [auxHMinus_neg _ hq]

/-- Fixed-residue generating function for $\Lambda^{1,2}_\omega$ in $q$-Pochhammer form
(Corollary 1.3(1)):
$\sum_{n \ge 0} |\Lambda^{1,2}_\omega(n)| q^n = q^{\omega^2} (-q^2; q^2)_\infty /
(q^2; q^2)_\infty$. -/
theorem residueGenFun_one_two_eq_qPochhammerInf {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 1 2 ω q =
      q ^ (ω ^ 2).toNat * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hadd := residueGenFun_one_two_add_neg ω hq
  have hsub := residueGenFun_one_two_sub_neg ω hq
  rw [auxHPlus_add_neg ω hq] at hadd
  rw [auxHMinus_neg ω hq, sub_self] at hsub
  have h2 : (2 : 𝕜) * residueGenFun 1 2 ω q =
      2 * (q ^ (ω ^ 2).toNat * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
    linear_combination hadd + hsub
  exact mul_left_cancel₀ (two_ne_zero (α := 𝕜)) h2

private lemma hasProd_qPochhammerInf {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ ↦ 1 - a * q ^ n) (TauCeti.qPochhammerInf a q) := by
  have h1 : Multipliable fun n : ℕ ↦ 1 - a * q ^ (n + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq a).congr fun n ↦ by ring
  have hp : HasProd (fun n : ℕ ↦ 1 - a * q ^ n)
      ((∏ i ∈ Finset.range 1, (1 - a * q ^ i)) * ∏' n : ℕ, (1 - a * q ^ (n + 1))) :=
    HasProd.prod_range_mul (f := fun n : ℕ ↦ 1 - a * q ^ n) (k := 1) h1.hasProd
  have hval : (∏ i ∈ Finset.range 1, (1 - a * q ^ i)) * ∏' n : ℕ, (1 - a * q ^ (n + 1)) =
      TauCeti.qPochhammerInf a q := by
    rw [QSeries.qPochhammerInf_eq_tprod a hq, ← hp.tprod_eq]
  rwa [hval] at hp

private lemma qPochhammerInf_neg_sq_div_eq_tprod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x : 𝕜} (hx : ‖x‖ < 1) :
    TauCeti.qPochhammerInf (-x ^ 2) (x ^ 2) / TauCeti.qPochhammerInf (x ^ 2) (x ^ 2) =
      ∏' n : ℕ, (1 + x ^ (2 * (n + 1))) / (1 - x ^ (2 * (n + 1))) := by
  have hx2 : ‖x ^ 2‖ < 1 := norm_pow_lt_one hx (by decide)
  have hnum : HasProd (fun n : ℕ ↦ 1 + x ^ (2 * (n + 1)))
      (TauCeti.qPochhammerInf (-x ^ 2) (x ^ 2)) :=
    (hasProd_qPochhammerInf (-x ^ 2) hx2).congr_fun fun n ↦ by
      rw [neg_mul, sub_neg_eq_add, ← pow_succ', ← pow_mul]
  have hden : HasProd (fun n : ℕ ↦ 1 - x ^ (2 * (n + 1)))
      (TauCeti.qPochhammerInf (x ^ 2) (x ^ 2)) :=
    (hasProd_qPochhammerInf (x ^ 2) hx2).congr_fun fun n ↦ by
      rw [← pow_succ', ← pow_mul]
  exact (hnum.div₀ hden
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hx2 hx2)).tprod_eq.symm

/-- **Corollary 1.3(1)** (`\eqref{number1}`): infinite-product evaluation of
`residueGenFun 1 2 ω x`. -/
theorem residueGenFun_one_two_eq_tprod {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] (ω : ℤ) {x : 𝕜} (hx : ‖x‖ < 1) :
    residueGenFun 1 2 ω x =
      x ^ (ω ^ 2).toNat * ∏' n : ℕ, (1 + x ^ (2 * (n + 1))) / (1 - x ^ (2 * (n + 1))) := by
  rw [residueGenFun_one_two_eq_qPochhammerInf ω hx, mul_div_assoc,
    qPochhammerInf_neg_sq_div_eq_tprod hx]

/-- **Corollary 1.3(1)** (`\eqref{number1}`) stated directly on the $(2, \mathbf{t})$-restricted
set `etLambdaResidueSet 1 2 ω n`. -/
theorem coro_one_three_one_etLambdaResidueSet {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] (ω : ℤ) {x : 𝕜} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((etLambdaResidueSet 1 2 ω n).card : 𝕜) * x ^ n) =
      x ^ (ω ^ 2).toNat * ∏' n : ℕ, (1 + x ^ (2 * (n + 1))) / (1 - x ^ (2 * (n + 1))) := by
  simp_rw [card_etLambdaResidueSet_eq]
  rw [← residueGenFun_def, residueGenFun_one_two_eq_tprod ω hx]

/-- Bivariate generating function identity `\eqref{eq:Lambda12-bi-gf}` for $\Lambda^{1,2}$ in
$q$-Pochhammer form. -/
theorem bivariateGenFun_one_two_eq_qPochhammerInf {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 1 2 x q =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf (-x * q) (q ^ 2) *
          TauCeti.qPochhammerInf (-x⁻¹ * q) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hadd := bivariateGenFun_one_two_add_inv_eval hx hq
  have hsub := bivariateGenFun_one_two_sub_inv_eq_zero hx hq
  have h2 : (2 : 𝕜) * bivariateGenFun 1 2 x q =
      2 * (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf (-x * q) (q ^ 2) *
          TauCeti.qPochhammerInf (-x⁻¹ * q) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
    linear_combination hadd + hsub
  exact mul_left_cancel₀ (two_ne_zero (α := 𝕜)) h2

/-- **Theorem 1.2(1)** (`\eqref{eq:1.2}`) in conjugate-strict realization `lambdaSet 1 2 n`. -/
theorem bivariateGenFun_one_two_eq_tprod {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {y x : 𝕜} (hy : y ≠ 0) (hx : ‖x‖ < 1) :
    (∑' n : ℕ, (∑ pi ∈ lambdaSet 1 2 n, y ^ twoResidue (arikiShift 1 2) pi) * x ^ n) =
      (∏' n : ℕ, (1 + x ^ (2 * (n + 1))) / (1 - x ^ (2 * (n + 1)))) *
        ∏' n : ℕ,
          (1 + y * x ^ (2 * n + 1)) * (1 + y⁻¹ * x ^ (2 * n + 1)) *
            (1 - x ^ (2 * (n + 1))) := by
  have hx2 : ‖x ^ 2‖ < 1 := norm_pow_lt_one hx (by decide)
  rw [← bivariateGenFun_eq_tsum_size 1 2 hy hx,
    bivariateGenFun_one_two_eq_qPochhammerInf hy hx,
    mul_div_right_comm, qPochhammerInf_neg_sq_div_eq_tprod hx]
  congr 1
  have hp1 : HasProd (fun n : ℕ ↦ 1 + y * x ^ (2 * n + 1))
      (TauCeti.qPochhammerInf (-y * x) (x ^ 2)) :=
    (hasProd_qPochhammerInf (-y * x) hx2).congr_fun fun n ↦ by
      rw [neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_mul, ← pow_succ']
  have hp2 : HasProd (fun n : ℕ ↦ 1 + y⁻¹ * x ^ (2 * n + 1))
      (TauCeti.qPochhammerInf (-y⁻¹ * x) (x ^ 2)) :=
    (hasProd_qPochhammerInf (-y⁻¹ * x) hx2).congr_fun fun n ↦ by
      rw [neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_mul, ← pow_succ']
  have hp3 : HasProd (fun n : ℕ ↦ 1 - x ^ (2 * (n + 1)))
      (TauCeti.qPochhammerInf (x ^ 2) (x ^ 2)) :=
    (hasProd_qPochhammerInf (x ^ 2) hx2).congr_fun fun n ↦ by
      rw [← pow_succ', ← pow_mul]
  exact ((hp1.mul hp2).mul hp3).tprod_eq.symm

/-- **Theorem 1.2(1)** (`\eqref{eq:1.2}`) stated directly on the $(2, \mathbf{t})$-restricted
set `etLambdaSet 1 2 n`. -/
theorem thm_one_two_one_etLambdaSet {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {y x : 𝕜} (hy : y ≠ 0) (hx : ‖x‖ < 1) :
    (∑' n : ℕ, (∑ mu ∈ etLambdaSet 1 2 n, y ^ twoResidue (arikiShift 1 2) mu) * x ^ n) =
      (∏' n : ℕ, (1 + x ^ (2 * (n + 1))) / (1 - x ^ (2 * (n + 1)))) *
        ∏' n : ℕ,
          (1 + y * x ^ (2 * n + 1)) * (1 + y⁻¹ * x ^ (2 * n + 1)) *
            (1 - x ^ (2 * (n + 1))) := by
  rw [← bivariateGenFun_one_two_eq_tprod hy hx]
  refine tsum_congr fun n ↦ ?_; congr 1
  rw [← map_conjMulti_etLambdaSet 1 2 n, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Equiv.coe_toEmbedding, twoResidue_conjMulti]

/-- **Corollary 4.1** ($[x^0]$ coefficient identity for $\Lambda^{1,2}$):
$\sum_{r, s \ge 0} \frac{q^{r^2 + s^2 + r + s} (q^2; q^2)_{r + s + 1}}
{(q^2; q^2)_r^2 (q^2; q^2)_s (q^2; q^2)_{s + 1}} = (-q^2; q^2)_\infty / (q^2; q^2)_\infty$. -/
theorem bivariateGenFun_one_two_coeff_zero_identity {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (p.1 ^ 2 + p.2 ^ 2 + p.1 + p.2) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2 + 1) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 ^ 2 *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2 *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.2 + 1))) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hres := residueGenFun_one_two_eq_qPochhammerInf 0 hq
  rw [residueGenFun_one_two_zero_eq_auxHPlus hq, auxHPlus_zero_eq_tsum_nat hq] at hres
  simpa using hres

/-- Total univariate generating function `\eqref{g_1(1)}` for $\Lambda^{1,2}$:
$\sum_{n \ge 0} |\Lambda^{1,2}(n)| q^n = (-q; q)_\infty (-q; q^2)_\infty$. -/
theorem tsum_card_lambdaSet_one_two_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((lambdaSet 1 2 n).card : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq (by decide)
  have hQinf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hbi := bivariateGenFun_one_two_eq_qPochhammerInf (x := (1 : 𝕜)) one_ne_zero hq
  rw [bivariateGenFun_eq_tsum_size 1 2 one_ne_zero hq] at hbi
  simp only [one_zpow, Finset.sum_const, nsmul_eq_mul, mul_one, inv_one, neg_one_mul] at hbi
  rw [hbi, QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq, show -q * q = -q ^ 2 by ring]
  field_simp [hQinf]

/-- Total univariate generating function `\eqref{g_1(1)}` stated directly on `etLambdaSet 1 2 n`. -/
theorem tsum_card_etLambdaSet_one_two_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((etLambdaSet 1 2 n).card : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  simp_rw [card_etLambdaSet_eq]
  exact tsum_card_lambdaSet_one_two_eq hq

/-! ### 5. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `bivariateGenFun_one_two_eq_qPochhammerInf` over $\mathbb{R}$ at
$x = 1/2$, $q = 1/4$, with nonzero value. -/
theorem bivariateGenFun_one_two_witness :
    bivariateGenFun 1 2 (1 / 2 : ℝ) (1 / 4) =
      TauCeti.qPochhammerInf (-(1 / 4 : ℝ) ^ 2) ((1 / 4 : ℝ) ^ 2) *
        (TauCeti.qPochhammerInf (-(1 / 2 : ℝ) * (1 / 4)) ((1 / 4 : ℝ) ^ 2) *
          TauCeti.qPochhammerInf (-(1 / 2 : ℝ)⁻¹ * (1 / 4)) ((1 / 4 : ℝ) ^ 2) *
          TauCeti.qPochhammerInf ((1 / 4 : ℝ) ^ 2) ((1 / 4 : ℝ) ^ 2)) /
        TauCeti.qPochhammerInf ((1 / 4 : ℝ) ^ 2) ((1 / 4 : ℝ) ^ 2) ∧
      bivariateGenFun 1 2 (1 / 2 : ℝ) (1 / 4) ≠ 0 := by
  have heq := bivariateGenFun_one_two_eq_qPochhammerInf (x := (1 / 2 : ℝ)) (q := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hQ : ‖(1 / 4 : ℝ) ^ 2‖ < 1 := by norm_num
  have h1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ (a := -(1 / 4 : ℝ) ^ 2) (by norm_num)
  have h2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ
    (a := -(1 / 2 : ℝ) * (1 / 4)) (by norm_num)
  have h3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ
    (a := -(1 / 2 : ℝ)⁻¹ * (1 / 4)) (by norm_num)
  have h4 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  exact div_ne_zero (mul_ne_zero h1 (mul_ne_zero (mul_ne_zero h2 h3) h4)) h4

/-- Concrete combinatorial non-vacuity witness showing `etLambdaResidueSet 1 2 (-1) 1` is
nonempty. -/
theorem etLambdaResidueSet_one_two_witness : (etLambdaResidueSet 1 2 (-1) 1).Nonempty := by
  rw [← Finset.card_pos, card_etLambdaResidueSet_eq, Finset.card_pos]
  have hs1 : IsStrictDiagram (staircaseDiagram 1) := isStrictDiagram_iff.mpr fun k hk ↦ by
    rw [diagLength_staircaseDiagram] at hk
    rw [rowLen_staircaseDiagram, rowLen_staircaseDiagram]; omega
  refine ⟨![⊥, staircaseDiagram 1], ?_⟩
  rw [mem_lambdaResidueSet, mem_lambdaSet, isStrictMultiRestricted_arikiShift_iff]
  refine ⟨⟨?_, fun s ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · simp [MultiPartition.size_def, Fin.sum_univ_two]
  · fin_cases s
    · exact isStrictDiagram_bot
    · exact hs1
  · fin_cases i
    · simp [YoungDiagram.rowLen_bot]
    · exact absurd hi (by decide)
  · rw [twoResidue_eq_sum_singleTwoResidue, Fin.sum_univ_two, arikiShift_apply, arikiShift_apply]
    have h1 := singleTwoResidue_zero_eq_staircase_sub_altSum 1
      ⟨staircaseDiagram 1, hs1, diagLength_staircaseDiagram 1⟩
    have hred : strictReducedDiagram (staircaseDiagram 1) = ⊥ := by
      rw [← (strictReducedDiagram (staircaseDiagram 1)).transpose_transpose]
      have h0 : (strictReducedDiagram (staircaseDiagram 1)).transpose = ⊥ := by
        apply YoungDiagram.rowLen_injective; funext k
        rw [rowLen_transpose_strictReducedDiagram hs1, diagLength_staircaseDiagram,
          rowLen_staircaseDiagram, YoungDiagram.rowLen_bot]; omega
      rw [h0]
      ext ⟨i, j⟩; simp
    rw [strictOfLenEquivBounded_apply, hred] at h1
    norm_num [singleTwoResidue_one, h1, altSum_def, Int.ceilHalf_def]

end Papers.arxiv_2209_07713
